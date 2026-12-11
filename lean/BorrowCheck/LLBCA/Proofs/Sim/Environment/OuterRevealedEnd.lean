module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport

/-!
# Forgettability through the writes of the lifetime-ending phase

Proof-only. A write replacing a node by one whose BC view is below the old view (at every shared
loan index) yields a value whose BC view is below the old one: every child that a BC view shows
sits at a covariant position, and the views do not show the other children
(`Write.toBC_subtype`). Hence forgettability survives such a write (Forgettable-Subtype), and in
particular the give-back of a value below the latest view of a mutable loan
(Subtype-MutableLoan-Right).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem toBC_set_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (hsub : BC.SubtypeM D Δ Γ Α .regular new.toBC old.toBC) :
    ∀ j (hj : j < ((vs.set i new).map Value.toBC).length),
      BC.SubtypeM D Δ Γ Α .regular ((vs.set i new).map Value.toBC)[j]
        ((vs.map Value.toBC)[j]'(by simpa using hj)) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    simp only [List.getElem_map, List.getElem_set_self,
      (List.getElem?_eq_some_iff.mp hget).2]
    simpa [(List.getElem?_eq_some_iff.mp hget).2] using hsub
  · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
    exact .reflOld rfl

/-- Local well-formedness gives it. -/
theorem Value.VariantsWf.of_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Bool} {v : Value} (hD : D.WellFormed)
    (h : v.WellFormed D Δ Γ Α a) : v.VariantsWf D Δ.toBC := by
  intro Q T n τs vs V hr _
  obtain ⟨Α', hw⟩ := h.read hr hD
  obtain ⟨-, ⟨T_d, -, -, hwf, -⟩, -⟩ := hw
  exact ⟨_, hwf⟩

/-- **Subtyping congruence along a write.** Replacing the node at `P` by one whose BC view is
    below the old one, at every shared loan index, gives a value whose BC view is below the old
    one, at every index. -/
theorem Write.toBC_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hsub : ∀ Α, BC.SubtypeM D Δ Γ Α .regular new.toBC old.toBC)
    (hvw : source.VariantsWf D Δ) :
    ∀ Α, BC.SubtypeM D Δ Γ Α .regular target.toBC source.toBC := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact hsub
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .reflOld rfl
  | derefBox hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub (hvw.child (e := .deref) rfl)
      intro Α
      simp only [Value.toBC]
      exact .box rfl rfl (hb Α)
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub (hvw.child (e := .deref) rfl)
      intro Α
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl) (hb _)
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub (hvw.child (e := .ifThenElse) rfl)
      intro Α
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl (.reflOld rfl) (hb Α)
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElse rfl rfl (hb Α) (.reflOld rfl)
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub (hvw.child (e := .loan) rfl)
      intro Α
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.reflOld rfl) (hb Α)
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub (hvw.child (e := .loan) rfl)
      intro Α
      cases vis with
      | false => simpa only [Value.toBC] using hb Α
      | true =>
          simp only [Value.toBC]
          exact .shrLoanOld rfl rfl (.reflOld rfl) (hb _)
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub (hvw.child (e := .loan) rfl)
      intro Α
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]; exact .reflOld rfl
          | true => simp only [Value.toBC]; exact .reflOld rfl
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (hb _) (.reflOld rfl)
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      intro Α
      cases vis with
      | false => simp only [Value.toBC]; exact .reflOld rfl
      | true => simp only [Value.toBC]; exact .reflOld rfl
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hsub (hvw.child (e := .field _) (by simpa [Value.childAt] using hget))
      intro Α
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simp) (toBC_set_subtype hget (hb Α))
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hsub (hvw.child (e := .field _) (by simpa [Value.childAt] using hget))
      intro Α
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]; exact .reflOld rfl
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              simp only [Value.toBC]; exact .reflOld rfl
      | true =>
          simp only [Value.toBC]
          exact .cons rfl rfl rfl (fun _ _ => .reflOld rfl) (by simp)
            (toBC_set_subtype hget (hb Α))
  | @fieldVariants source new target inner inner' T n τs vs V i P Q hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hsub (hvw.child (e := .field _) (by simpa [Value.childAt] using hget))
      intro Α
      by_cases hn : n < V.length
      · obtain ⟨x, hwfV⟩ := hvw [] T n τs vs V (.base rfl rfl) hn
        simp only [Value.toBC]
        exact BC.SubtypeM.variants_set_fields_of_set hwfV (by simp) fun j hj _ =>
          toBC_set_subtype hget (hb Α) j hj
      · have hle : V.length ≤ n := by omega
        simp only [Value.toBC, List.set_eq_of_length_le hle]
        exact .reflOld rfl

/-- **Forgettability through a write below** (Forgettable-Subtype after `Write.toBC_subtype`). -/
theorem BC.Forgettable.write {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {source target old new : Value} {P : PathElems}
    (hf : BC.Forgettable D Δ Γ Α inside source.toBC)
    (hwrite : Write source P new target) (hread : Read source P old)
    (hsub : ∀ Α, BC.SubtypeM D Δ Γ Α .regular new.toBC old.toBC)
    (hvw : source.VariantsWf D Δ) :
    BC.Forgettable D Δ Γ Α inside target.toBC :=
  .subtype (Write.toBC_subtype hwrite hread hsub hvw Α) hf

/-- **The give-back into a mutable loan keeps forgettability**: a forgettable value with a
    visible mutable loan at `P` stays forgettable when the loan is replaced by a value whose BC
    view is below the loan's latest view (Subtype-MutableLoan-Right, then Forgettable-Subtype; the
    forgettability of the latest view itself is Forgettable-MutableLoan's premise). -/
theorem BC.Forgettable.giveBack {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {source target new : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : BC.Forgettable D Δ Γ Α inside source.toBC)
    (hread : Read source P (.mutLoan true ℓ α₀ α τ_f τs)) (hwrite : Write source P new target)
    (hsub : ∀ Α, BC.SubtypeM D Δ Γ Α .regular new.toBC (latestFuture τ_f τs))
    (hvw : source.VariantsWf D Δ) :
    BC.Forgettable D Δ Γ Α inside target.toBC :=
  BC.Forgettable.write hf hwrite hread (fun Α => by
    simp only [Value.toBC]
    exact .mutLoanRightOld (α := some α) rfl (by simp [BC.LftVar.ofOpt]) (hsub Α)) hvw

/-! ## `outer_revealed_covered` across one write of the lifetime-ending phase -/

/-- The cycle-entry kind of a node: `some none` for a cyclic reserved borrow, `some (some ℓ)` for
    a cyclic mutable loan of identifier `ℓ`. -/
def Value.escKind : Value → Option (Option LoanId)
  | .cyclicResBorrow .. => some none
  | .cyclicMutLoan _ ℓ _ _ _ _ => some (some ℓ)
  | _ => none

/-- Proof-only (`reports/bc3-assess-orc-cyclic.md` §4, option B): `u`, read at `P` in `root`, is an
    *escaped cycle entry*: a cyclic reserved borrow, or a cyclic mutable loan `ℓ` with no mutable
    borrow `ℓ` strictly above it. `closed_cycles` excludes both from a forget-free position; a
    lifetime-ending run creates them only by a give-back, below the cover of the loan given
    back into. -/
def Value.EscapedAt (u root : Value) (P : PathElems) : Prop :=
  u.escKind = some none ∨ ∃ ℓ, u.escKind = some (some ℓ) ∧
    ∀ S T y, P = S ++ T → T ≠ [] → Read root S y → y.mutBorrowId ≠ some ℓ

/-- `outer_revealed_covered` with a fixed exemption set `X` in place of `hidden(Ω)`, during the
    runtime phase of `Reorg-EndLifetimes`: a step made of two writes changes the hidden lifetimes
    of its intermediate state, not those of its end. The covers are forgettable in a fixed
    context `Θ` (`Env.hctx` of the phase entry, or `Γ ∪ {X, ∅}`). Besides the nodes with a hard
    initial lifetime neither frozen nor exempt, the escaped cycle entries (`Value.EscapedAt`) are
    covered: proof-only, vacuous at the phase entry by `closed_cycles`
    (`Env.OuterRevealedCovered.at`). -/
def Env.OuterRevealedCoveredAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (X : List Lifetime)
    (Θ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (Q₀ : PathElems) (e : PathElem) (R : PathElems)
    (y c u : Value),
    (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u.EscapedAt root (Q₀ ++ e :: R) →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Θ Α inside w.toBC

/-- The exemption set only matters as a set (the forgettability context is kept). -/
theorem Env.OuterRevealedCoveredAt.congrX {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Θ : BC.LftCtx}
    {X X' : List Lifetime} {Ω : Env} (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω)
    (hX : ∀ a, a ∈ X' ↔ a ∈ X) : Env.OuterRevealedCoveredAt D Δ Γ X' Θ Ω := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb hob
  have hob' : (∃ a ∈ u.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u.EscapedAt root (Q₀ ++ e :: R) :=
    hob.imp_left fun ⟨a, ha, hfz, hh⟩ => ⟨a, ha, hfz, fun h' => hh ((hX a).mpr h')⟩
  exact h x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb hob'

/-- The exemption set only matters as a set, with the forgettability context `Γ ∪ {X, ∅}`. -/
theorem Env.OuterRevealedCoveredAt.congr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X X' : List Lifetime} {Ω : Env} (h : Env.OuterRevealedCoveredAt D Δ Γ X (Γ.extend X []) Ω)
    (hX : ∀ a, a ∈ X' ↔ a ∈ X) : Env.OuterRevealedCoveredAt D Δ Γ X' (Γ.extend X' []) Ω := by
  rw [BC.LftCtx.extend_nil_congr Γ hX]
  exact h.congrX hX

theorem Env.OuterRevealedCoveredAt.covered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Θ : BC.LftCtx}
    {X : List Lifetime} {Ω : Env} (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω)
    (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Γ Ω) := by
      first
        | exact BC.Ctx.Le.refl _
        | exact Env.extend_le_hctx _ _) :
    Env.OuterRevealedCovered D Δ Γ Ω :=
  fun x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb hq => by
    obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ :=
      h.congrX hX x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb (.inl hq)
    exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hΘ⟩

/-- A write strictly below a node keeps its mutable borrow identifier. -/
theorem Write.mutBorrowId_cons {y nv x : Value} {e : PathElem} {S : PathElems}
    (h : Write y (e :: S) nv x) : x.mutBorrowId = y.mutBorrowId := by
  cases h with
  | base hP _ => cases hP
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all [Value.mutBorrowId]

/-- Forward through a write, a node at a path not extending the written one, or (`hswap`) at any
    path when the written node keeps the children and the identifier of the replaced one, has an
    image with the same mutable borrow identifier. -/
theorem Write.mutBorrowId_fwd {v v' n nv y : Value} {P S : PathElems}
    (hw : Write v P nv v') (hr : Read v P n)
    (hS : ¬ P <+: S ∨ ((∀ e, nv.childAt e = n.childAt e) ∧ nv.mutBorrowId = n.mutBorrowId))
    (hy : Read v S y) : ∃ y', Read v' S y' ∧ y'.mutBorrowId = y.mutBorrowId := by
  by_cases hPS : P <+: S
  · rcases hS with hS | ⟨hchild, hid⟩
    · exact absurd hPS hS
    obtain ⟨T, rfl⟩ := hPS
    obtain ⟨m, hm, hmT⟩ := hy.split
    obtain rfl : m = n := Read.det hm hr
    cases T with
    | nil =>
        obtain rfl : y = m := Read.det hmT (.base rfl rfl)
        exact ⟨nv, by simpa using hw.readback, hid⟩
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        rw [← hchild] at hc
        exact ⟨y, hw.readback.append (Read.cons_iff.mpr ⟨c, hc, hcT⟩), rfl⟩
  · by_cases hSP : S <+: P
    · obtain ⟨T, rfl⟩ := hSP
      cases T with
      | nil => exact absurd (by simp) hPS
      | cons e T =>
          obtain ⟨v₁, v₁', hv₁, hwT, hwR⟩ := Write.split hw
          obtain rfl : v₁ = y := Read.det hv₁ hy
          exact ⟨v₁', hwR.readback, hwT.mutBorrowId_cons⟩
    · exact ⟨y, (Write.read_disjoint_value hw ⟨hPS, hSP⟩).mpr hy, rfl⟩

/-- Back through a write, a node keeps its escape status when every ancestor has an image with
    the same mutable borrow identifier. -/
theorem Value.EscapedAt.back {v v' u : Value} {Z : PathElems}
    (hfwd : ∀ S y, S <+: Z → Read v S y → ∃ y', Read v' S y' ∧ y'.mutBorrowId = y.mutBorrowId)
    (h : u.EscapedAt v' Z) : u.EscapedAt v Z := by
  refine h.imp_right fun ⟨ℓ, hk, hall⟩ => ⟨ℓ, hk, fun S T y hZ hT hy hid => ?_⟩
  obtain ⟨y', hy', hid'⟩ := hfwd S y ⟨T, hZ.symm⟩ hy
  exact hall S T y' hZ hT hy' (hid'.trans hid)

/-- A write strictly below a node keeps its cycle-entry kind. -/
theorem Write.escKind_cons {y nv x : Value} {e : PathElem} {S : PathElems}
    (h : Write y (e :: S) nv x) : x.escKind = y.escKind := by
  cases h with
  | base hP _ => cases hP
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all [Value.escKind]

/-- Back through a write of `nv` over `n`, the escape status of a node at a path not extending the
    written one, or (`hswap`) at any path when `nv` keeps the children and the identifier of
    `n`. -/
theorem Value.EscapedAt.back_write {v v' n nv u u' : Value} {P Z : PathElems}
    (hw : Write v P nv v') (hr : Read v P n)
    (hZ : ¬ P <+: Z ∨ ((∀ e, nv.childAt e = n.childAt e) ∧ nv.mutBorrowId = n.mutBorrowId))
    (hk : u'.escKind = u.escKind) (h : u'.EscapedAt v' Z) : u.EscapedAt v Z := by
  have h' : u.EscapedAt v' Z := by
    unfold Value.EscapedAt at h ⊢
    rwa [hk] at h
  refine Value.EscapedAt.back (fun S y hSZ hy => Write.mutBorrowId_fwd hw hr ?_ hy) h'
  exact hZ.imp_left fun h₁ h₂ => h₁ (h₂.trans hSZ)

/-- The writes at and below an ancestor-or-self of the written path keep forgettability when the
    written node's BC view is below the replaced one (`BC.Forgettable.write`). -/
theorem Write.forgettable_pre {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {root n nv : Value} {P : PathElems} (hr : Read root P n)
    (hsub : ∀ Α, BC.SubtypeM D Δ Γ Α .regular nv.toBC n.toBC) (hvw : root.VariantsWf D Δ) :
    ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ Γ Α inside x.toBC → BC.Forgettable D Δ Γ Α inside x'.toBC := by
  intro R T x x' Α inside hT hx hwx hf
  subst hT
  obtain ⟨m, hm, hmT⟩ := hr.split
  obtain rfl : m = x := Read.det hm hx
  exact BC.Forgettable.write hf hwx hmT hsub (hvw.read hx)

/-- Forward through a write, a node at a path that does not strictly extend the written one has
    an image at the same path, whose BC view keeps `Q` when the writes at and below an
    ancestor-or-self of the written path carry `Q`. -/
theorem Write.read_fwd_not_below {Q : BC.Ty → Prop} {v v' nv w : Value} {P R : PathElems}
    (hw : Write v P nv v')
    (hpre : ∀ T x x', P = R ++ T → Read v R x → Write x T nv x' → Q x.toBC → Q x'.toBC)
    (hR : ∀ e S, R ≠ P ++ e :: S) (hrw : Read v R w) (hq : Q w.toBC) :
    ∃ w', Read v' R w' ∧ Q w'.toBC := by
  by_cases hRP : R <+: P
  · obtain ⟨T, rfl⟩ := hRP
    obtain ⟨v₁, v₁', hv₁, hwT, hwR⟩ := Write.split hw
    obtain rfl : v₁ = w := Read.det hv₁ hrw
    exact ⟨v₁', hwR.readback, hpre T v₁ v₁' rfl hv₁ hwT hq⟩
  · have hPR : ¬ P <+: R := by
      rintro ⟨S, rfl⟩
      cases S with
      | nil => exact hRP (by simp)
      | cons e S => exact hR e S rfl
    exact ⟨w, (Write.read_disjoint_value hw ⟨hPR, hRP⟩).mpr hrw, hq⟩

/-- A cover read in the source at `Q₀ ++ e :: R₁`, not strictly below the written path, gives a
    cover below the target's container `y'` at the same relative path. -/
theorem Write.cover_fwd {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {root root' nv y' c' w : Value} {P Q₀ R₁ : PathElems} {e : PathElem}
    {Α : BC.LftSet} {inside : Bool} (hw : Write root P nv root')
    (hpre : ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ Γ Α inside x.toBC → BC.Forgettable D Δ Γ Α inside x'.toBC)
    (hy' : Read root' Q₀ y') (hyc : y'.childAt e = some c')
    (hR : ∀ e' S, Q₀ ++ e :: R₁ ≠ P ++ e' :: S) (hrw : Read root (Q₀ ++ e :: R₁) w)
    (hf : BC.Forgettable D Δ Γ Α inside w.toBC) :
    ∃ w', Read c' R₁ w' ∧ BC.Forgettable D Δ Γ Α inside w'.toBC := by
  obtain ⟨w', hw', hf'⟩ := Write.read_fwd_not_below
    (Q := BC.Forgettable D Δ Γ Α inside) hw
    (fun T x x' hT hx hwx => hpre _ T x x' Α inside hT hx hwx) hR hrw hf
  obtain ⟨y₃, hy₃, hrest'⟩ := hw'.split
  obtain rfl : y₃ = y' := Read.det hy₃ hy'
  obtain ⟨c₃, hc₃, hcw⟩ := Read.cons_iff.mp hrest'
  obtain rfl : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
  exact ⟨w', hcw, hf'⟩

/-- **`outer_revealed_covered` across a write below a cover.** Replacing, at a path `P` invisible
    in its binding, a node `n` by a node `nv` whose BC view is below `n`'s keeps
    `outer_revealed_covered` when every node of `nv` that needs a cover finds it above `n`: `n`
    is then itself a node with a hard initial lifetime neither frozen nor hidden, other than a
    mutable borrow (`hnew`). The covers above `P` stay forgettable (`BC.Forgettable.write`). -/
theorem Env.OuterRevealedCoveredAt.write_cover {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hvw : root.VariantsWf D Δ.toBC) (hP : ¬ root.VisibleAlong P)
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC Θ Α .regular nv.toBC n.toBC)
    (hnew : ∀ S u', Read nv S u' → nv.ForgetFreeAlong S →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u'.EscapedAt root' (P ++ S) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ a ∈ n.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ n.EscapedAt root P)) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  have hcov : ∀ {R₁ R₂ : PathElems} {w : Value} {Α : BC.LftSet} {inside : Bool},
      R = R₁ ++ R₂ → Read c' R₁ w →
      BC.Forgettable D Δ.toBC Θ Α inside w.toBC →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧ ∃ Α inside,
        BC.Forgettable D Δ.toBC Θ Α inside w.toBC :=
    fun {R₁ R₂ w Α inside} hR hw₁ hf => ⟨R₁, R₂, w, hR, hw₁, Α, inside, by
      exact hf⟩
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
    exact hcov hR hw₁ hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hpre := Write.forgettable_pre hr hsub hvw
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    refine hP ((Write.visibleAlong_iff hw P (fun e' S' he' => ?_)).mp hvis.of_append)
    have := congrArg List.length he'
    simp at this
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  obtain ⟨y, hy, hct₀⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
    rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S, hZ, -⟩ | ⟨S, -, hS, old, hold, hwo⟩
    · exact ⟨y', hs, hct⟩
    · exact absurd ⟨S, hZ.symm⟩ hnotext
    · cases S with
      | nil => exact absurd rfl hS
      | cons e₁ S => exact ⟨old, hold, (hwo.isContentContainer_cons).mp hct⟩
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  rcases hw.read_cases hZ with ⟨hd, hu₀⟩ | ⟨S, hZS, hnS⟩ | ⟨S, hPS, hS, old, hold, hwo⟩
  · -- the node is off the written path
    obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hfree₀ := Write.forgetFreeAlong_back_above hw
      (fun e' S hS => hd.1 ⟨e' :: S, hS.symm⟩) hfree
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c u' hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcu hfree₀ hmb (hob.imp_right (Value.EscapedAt.back_write hw hr (.inl hd.1) rfl))
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S hS => hd.1 ⟨e' :: S ++ R₂, by rw [← List.append_assoc, ← hS]; simp⟩)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact hcov rfl hw' hf'
  · -- a node of `nv`: covered above `n`
    have hfreeP : root.ForgetFreeAlong P := by
      have h₁ : root'.ForgetFreeAlong P := by
        rw [List.append_cons] at hZS
        exact (hZS ▸ (show root'.ForgetFreeAlong (Q₀ ++ [e] ++ R) by simpa using hfree)).of_append
      exact Write.forgetFreeAlong_back_above hw (fun e' S h' => by
        have := congrArg List.length h'
        simp at this) h₁
    have hnvfree : nv.ForgetFreeAlong S := by
      have h₁ : root'.ForgetFreeAlong (P ++ S) := by
        rw [← hZS]; exact hfree
      exact Value.forgetFreeAlong_append_read h₁ hw.readback
    obtain ⟨hnmb, hnob⟩ := hnew S u' hnS hnvfree hmb (by rw [← hZS]; exact hob)
    obtain ⟨RP, hPe, hRS⟩ : ∃ RP, P = Q₀ ++ e :: RP ∧ R = RP ++ S := by
      rcases List.append_eq_append_iff.mp hZS with ⟨a', hQ, hX⟩ | ⟨c'', hQ, hX⟩
      · cases a' with
        | nil =>
            simp only [List.append_nil] at hQ
            exact absurd (hQ ▸ List.prefix_refl Q₀) hnotext
        | cons e' RP =>
            simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨rfl, rfl⟩ := hX
            exact ⟨RP, hQ, rfl⟩
      · exact absurd ⟨c'', hQ.symm⟩ hnotext
    subst hPe hRS
    obtain ⟨y₂, hy₂, hrest⟩ := hr.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcn⟩ := Read.cons_iff.mp hrest
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e RP y₂ c n hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcn hfreeP hnmb hnob
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact hcov (R₂ := R₂ ++ S) (by simp) hw' hf'
  · -- a strict ancestor of the written node
    cases S with
    | nil => exact absurd rfl hS
    | cons e₁ S =>
    have hfree₀ := Write.forgetFreeAlong_back_above hw (fun e' S' h' => by
      have := congrArg List.length h'
      rw [hPS] at this
      simp at this) hfree
    obtain ⟨y₂, hy₂, hrest⟩ := hold.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hmb₀ : ∀ ℓ α₀ α τ_p_0 τ_p w, old ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      intro ℓ α₀ α τ_p_0 τ_p w hu'
      obtain ⟨w', rfl⟩ := hwo.mutBorrow_cons hu'
      exact hmb _ _ _ _ _ _ rfl
    have hnotP : ¬ P <+: Q₀ ++ e :: R := fun h' => by
      have := h'.length_le
      rw [hPS] at this
      simp at this; omega
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c old hmem₀ hvis₀ hy₂
      hct₀ hyc₀ hcu hfree₀ hmb₀ (hob.imp
        (fun ⟨a, ha, hq⟩ => ⟨a, hwo.hardInitLfts_cons ▸ ha, hq⟩)
        (Value.EscapedAt.back_write hw hr (.inl hnotP) hwo.escKind_cons))
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        rw [hPS] at this
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact hcov rfl hw' hf'

/-- Back through a write of `nv` over `n` that moves the only content `c` of `n` from `e₀` to
    `e₁` (same identifier), the escape status of a node in the content. -/
theorem Value.EscapedAt.back_relabel {v v' n nv u c : Value} {P S₁ : PathElems}
    {e₀ e₁ : PathElem} (hw : Write v P nv v') (hr : Read v P n)
    (hid : nv.mutBorrowId = n.mutBorrowId) (hc : n.childAt e₀ = some c)
    (hc' : nv.childAt e₁ = some c) (h : u.EscapedAt v' (P ++ e₁ :: S₁)) :
    u.EscapedAt v (P ++ e₀ :: S₁) := by
  refine h.imp_right fun ⟨ℓ, hk, hall⟩ => ⟨ℓ, hk, fun S T y hZ hT hy hidy => ?_⟩
  have hatP : ∀ {T'}, P ++ e₁ :: S₁ = P ++ T' → T' ≠ [] → Read v P y → False := by
    intro T' hZ' hT' hyP
    obtain rfl : y = n := Read.det hyP hr
    exact hall P T' nv hZ' hT' hw.readback (hid.trans hidy)
  have hSZ : S <+: P ++ e₀ :: S₁ := ⟨T, hZ.symm⟩
  rcases List.prefix_or_prefix_of_prefix hSZ (List.prefix_append P _) with hSP | ⟨W, rfl⟩
  · by_cases hPS : P <+: S
    · obtain rfl : S = P := hSP.eq_of_length (le_antisymm hSP.length_le hPS.length_le)
      exact hatP rfl (by simp) hy
    · obtain ⟨y', hy', hid'⟩ := Write.mutBorrowId_fwd hw hr (.inl hPS) hy
      obtain ⟨T', rfl⟩ := hSP
      refine hall S (T' ++ e₁ :: S₁) y' (by simp) (by simp) hy' (hid'.trans hidy)
  · rw [List.append_assoc] at hZ
    have hWT : W ++ T = e₀ :: S₁ := (List.append_cancel_left hZ).symm
    cases W with
    | nil => exact hatP rfl (by simp) (by simpa using hy)
    | cons e' S₂ =>
        simp only [List.cons_append, List.cons.injEq] at hWT
        obtain ⟨rfl, rfl⟩ := hWT
        obtain ⟨m, hm, hmy⟩ := hy.split
        obtain rfl : m = n := Read.det hm hr
        obtain ⟨d, hd, hdy⟩ := Read.cons_iff.mp hmy
        obtain rfl : d = c := Option.some.inj (hd.symm.trans hc)
        exact hall (P ++ e₁ :: S₂) T y (by simp) hT
          (hw.readback.append (Read.cons_iff.mpr ⟨d, hc', hdy⟩)) hidy

/-- **`outer_revealed_covered` across a relabelling write**: replacing, at a path `P` invisible in
    its binding, a node `n` whose content `c` sits at `e₀` by a node `nv` with the same content at
    `e₁` only, with the same mutable borrow identifier, no hard initial lifetime, no cycle-entry
    kind and a BC view below `n`'s: the nodes of the content keep their covers, moved along. -/
theorem Env.OuterRevealedCoveredAt.write_relabel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hvw : root.VariantsWf D Δ.toBC) (hP : ¬ root.VisibleAlong P)
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC Θ Α .regular nv.toBC n.toBC)
    {e₀ e₁ : PathElem} {c₀ : Value} (hn0 : n.childAt e₀ = some c₀)
    (hnv : ∀ e d, nv.childAt e = some d → e = e₁ ∧ d = c₀)
    (hfs : nv.forgetSourceAt e₁ = none → n.forgetSourceAt e₀ = none)
    (hhard : nv.hardInitLfts = ∅) (hkind : nv.escKind = none)
    (hid : nv.mutBorrowId = n.mutBorrowId) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  have hcov : ∀ {R₁ R₂ : PathElems} {w : Value} {Α : BC.LftSet} {inside : Bool},
      R = R₁ ++ R₂ → Read c' R₁ w →
      BC.Forgettable D Δ.toBC Θ Α inside w.toBC →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧ ∃ Α inside,
        BC.Forgettable D Δ.toBC Θ Α inside w.toBC :=
    fun {R₁ R₂ w Α inside} hR hw₁ hf => ⟨R₁, R₂, w, hR, hw₁, Α, inside, by
      exact hf⟩
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
    exact hcov hR hw₁ hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hpre := Write.forgettable_pre hr hsub hvw
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    refine hP ((Write.visibleAlong_iff hw P (fun e' S' he' => ?_)).mp hvis.of_append)
    have := congrArg List.length he'
    simp at this
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  obtain ⟨y, hy, hct₀⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
    rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S, hZ, -⟩ | ⟨S, -, hS, old, hold, hwo⟩
    · exact ⟨y', hs, hct⟩
    · exact absurd ⟨S, hZ.symm⟩ hnotext
    · cases S with
      | nil => exact absurd rfl hS
      | cons e₁ S => exact ⟨old, hold, (hwo.isContentContainer_cons).mp hct⟩
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  rcases hw.read_cases hZ with ⟨hd, hu₀⟩ | ⟨S, hZS, hnS⟩ | ⟨S, hPS, hS, old, hold, hwo⟩
  · -- the node is off the written path
    obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hfree₀ := Write.forgetFreeAlong_back_above hw
      (fun e' S hS => hd.1 ⟨e' :: S, hS.symm⟩) hfree
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c u' hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcu hfree₀ hmb (hob.imp_right (Value.EscapedAt.back_write hw hr (.inl hd.1) rfl))
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S hS => hd.1 ⟨e' :: S ++ R₂, by rw [← List.append_assoc, ← hS]; simp⟩)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact hcov rfl hw' hf'
  · -- a node of `nv`: its content, moved from `e₀` to `e₁`
    cases S with
    | nil =>
        obtain rfl : u' = nv := Read.det hnS (.base rfl rfl)
        rcases hob with ⟨a, ha, -⟩ | hesc
        · rw [hhard] at ha
          simp at ha
        · rcases hesc with hk | ⟨ℓ, hk, -⟩
          · rw [hkind] at hk
            cases hk
          · rw [hkind] at hk
            cases hk
    | cons e' S₁ =>
    obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hnS
    obtain ⟨rfl, rfl⟩ := hnv e' d hd
    have hfreeP : root.ForgetFreeAlong P := by
      have h₁ : root'.ForgetFreeAlong P := by
        rw [List.append_cons] at hZS
        exact (hZS ▸ (show root'.ForgetFreeAlong (Q₀ ++ [e] ++ R) by simpa using hfree)).of_append
      exact Write.forgetFreeAlong_back_above hw (fun e' S h' => by
        have := congrArg List.length h'
        simp at this) h₁
    have hnvfree : nv.ForgetFreeAlong (e' :: S₁) := by
      have h₁ : root'.ForgetFreeAlong (P ++ e' :: S₁) := by
        rw [← hZS]; exact hfree
      exact Value.forgetFreeAlong_append_read h₁ hw.readback
    obtain ⟨RP, hPe, hRS⟩ : ∃ RP, P = Q₀ ++ e :: RP ∧ R = RP ++ e' :: S₁ := by
      rcases List.append_eq_append_iff.mp hZS with ⟨a', hQ, hX⟩ | ⟨c'', hQ, hX⟩
      · cases a' with
        | nil =>
            simp only [List.append_nil] at hQ
            exact absurd (hQ ▸ List.prefix_refl Q₀) hnotext
        | cons e'' RP =>
            simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨rfl, rfl⟩ := hX
            exact ⟨RP, hQ, rfl⟩
      · exact absurd ⟨c'', hQ.symm⟩ hnotext
    subst hPe hRS
    obtain ⟨y₂, hy₂, hrest⟩ := hr.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcn⟩ := Read.cons_iff.mp hrest
    have hu₀ : Read c (RP ++ e₀ :: S₁) u' := hcn.append (Read.cons_iff.mpr ⟨d, hn0, hdS⟩)
    have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: (RP ++ e₀ :: S₁)) := by
      have heq : Q₀ ++ e :: (RP ++ e₀ :: S₁) = (Q₀ ++ e :: RP) ++ e₀ :: S₁ := by simp
      rw [heq]
      refine hfreeP.append fun w hw' => ?_
      obtain rfl : w = n := Read.det hw' hr
      refine ⟨hfs hnvfree.1, fun c₁ hc₁ => ?_⟩
      rw [hn0] at hc₁
      cases hc₁
      exact hnvfree.2 d hd
    have hob₀ : (∃ a ∈ u'.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨
        u'.EscapedAt root (Q₀ ++ e :: (RP ++ e₀ :: S₁)) := by
      refine hob.imp_right fun hesc => ?_
      have h₁ := Value.EscapedAt.back_relabel (S₁ := S₁) hw hr hid hn0 hd (by simpa using hesc)
      simpa using h₁
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e (RP ++ e₀ :: S₁) y₂ c u' hmem₀
      hvis₀ hy₂ hct₀ hyc₀ hu₀ hfree₀ hmb hob₀
    rcases List.prefix_or_prefix_of_prefix ⟨R₂, hR.symm⟩ (List.prefix_append RP (e₀ :: S₁)) with
      ⟨U, rfl⟩ | ⟨W, hW⟩
    · obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
        (fun e'' S' hS' => by
          have := congrArg List.length hS'
          simp at this)
        (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
      exact hcov (R₂ := U ++ e' :: S₁) (by simp) hw' hf'
    · subst hW
      rw [List.append_assoc] at hR
      have hWR : e₀ :: S₁ = W ++ R₂ := List.append_cancel_left hR
      cases W with
      | nil =>
          obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := RP)
            (fun e'' S' hS' => by
              have := congrArg List.length hS'
              simp at this)
            (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, by simpa using hw₁⟩)) hf
          exact hcov (R₂ := e' :: S₁) rfl hw' hf'
      | cons e'' S₃ =>
          simp only [List.cons_append, List.cons.injEq] at hWR
          obtain ⟨rfl, rfl⟩ := hWR
          obtain ⟨m, hm, hmw⟩ := hw₁.split
          obtain rfl : m = n := Read.det hm hcn
          obtain ⟨d', hd', hdw⟩ := Read.cons_iff.mp hmw
          obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hn0)
          have hP' : Read root' (Q₀ ++ e :: RP) nv := hw.readback
          obtain ⟨y₃, hy₃, hrest'⟩ := hP'.split
          obtain rfl : y₃ = y' := Read.det hy₃ hy'
          obtain ⟨c₃, hc₃, hcnv⟩ := Read.cons_iff.mp hrest'
          obtain rfl : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
          exact hcov (R₁ := RP ++ e' :: S₃) (R₂ := R₂) (by simp)
            (hcnv.append (Read.cons_iff.mpr ⟨d', hd, hdw⟩)) hf
  · -- a strict ancestor of the written node
    cases S with
    | nil => exact absurd rfl hS
    | cons e₁ S =>
    have hfree₀ := Write.forgetFreeAlong_back_above hw (fun e' S' h' => by
      have := congrArg List.length h'
      rw [hPS] at this
      simp at this) hfree
    obtain ⟨y₂, hy₂, hrest⟩ := hold.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hmb₀ : ∀ ℓ α₀ α τ_p_0 τ_p w, old ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      intro ℓ α₀ α τ_p_0 τ_p w hu'
      obtain ⟨w', rfl⟩ := hwo.mutBorrow_cons hu'
      exact hmb _ _ _ _ _ _ rfl
    have hnotP : ¬ P <+: Q₀ ++ e :: R := fun h' => by
      have := h'.length_le
      rw [hPS] at this
      simp at this; omega
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c old hmem₀ hvis₀ hy₂
      hct₀ hyc₀ hcu hfree₀ hmb₀ (hob.imp
        (fun ⟨a, ha, hq⟩ => ⟨a, hwo.hardInitLfts_cons ▸ ha, hq⟩)
        (Value.EscapedAt.back_write hw hr (.inl hnotP) hwo.escKind_cons))
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        rw [hPS] at this
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact hcov rfl hw' hf'

/-- **`outer_revealed_covered` across a node swap with hard lifetimes**:
    `Env.OuterRevealedCovered.swap_of_hctx` for a node `nv` whose hard initial lifetimes are among
    those of `n` (and `n` is not a mutable borrow when `nv` has some), and whose BC view is
    below `n`'s: a node needing a cover at the written position finds `n`'s. -/
theorem Env.OuterRevealedCoveredAt.swap_hard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hvw : root.VariantsWf D Δ.toBC)
    (hid : nv.mutBorrowId = n.mutBorrowId)
    (hkind : nv.escKind = none ∨ nv.escKind = n.escKind ∨ ¬ nv.EscapedAt root' P)
    (hP : ¬ root.VisibleAlong P ∨ (¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none))
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : ∀ a ∈ nv.hardInitLfts, a ∈ n.hardInitLfts)
    (hmbn : nv.hardInitLfts.Nonempty → ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC Θ Α .regular nv.toBC n.toBC) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
    refine ⟨R₁, R₂, w, hR, hw₁, Α, inside, ?_⟩
    exact hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    rcases hP with hP | ⟨hnc, hleaf⟩
    · refine hP ((Write.visibleAlong_iff hw P (fun e' S' he' => ?_)).mp hvis.of_append)
      have := congrArg List.length he'
      simp at this
    · obtain ⟨m, hm, hmS⟩ := hy'.split
      have hmn : m = nv := Read.det hm hw.readback
      subst hmn
      cases S with
      | nil => exact hnc ((Read.det hmS (.base rfl rfl)) ▸ hct)
      | cons e₁ S =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmS
          rw [hleaf] at hd
          cases hd
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  obtain ⟨y, hy, hyy⟩ := Write.read_back_swap hw hr hchild hy'
  have hct₀ : y.IsContentContainer := by
    rcases hyy with rfl | ⟨rfl, -⟩ | ⟨T, hT, -, hwT⟩
    · exact hct
    · exact absurd ⟨[], by simp⟩ hnotext
    · cases T with
      | nil => exact absurd rfl hT
      | cons e₁ T => exact (hwT.isContentContainer_cons).mp hct
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  obtain ⟨u, hu₀, huu⟩ := Write.read_back_swap hw hr hchild hZ
  obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
  have hy₂y : y₂ = y := Read.det hy₂ hy
  subst y₂
  obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
  have hfacts : ((∃ a ∈ u.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u.EscapedAt root (Q₀ ++ e :: R)) ∧
      ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rcases huu with rfl | ⟨hZP, hun⟩ | ⟨T, hT, hPT, hwT⟩
    · exact ⟨hob.imp_right (Value.EscapedAt.back_write hw hr (.inr ⟨hchild, hid⟩) rfl), hmb⟩
    · rw [hZP] at hu₀
      obtain rfl : u = n := Read.det hu₀ hr
      rw [hun] at hob
      rcases hob with ⟨a, ha, hq⟩ | hesc
      · exact ⟨.inl ⟨a, hhard a ha, hq⟩, hmbn ⟨a, ha⟩⟩
      · have hk : nv.escKind = u.escKind := by
          rcases hkind with hk | hk | hne
          · rcases hesc with hk' | ⟨ℓ, hk', -⟩
            · rw [hk] at hk'
              cases hk'
            · rw [hk] at hk'
              cases hk'
          · exact hk
          · exact absurd (hZP ▸ hesc) hne
        refine ⟨.inr (Value.EscapedAt.back_write hw hr (.inr ⟨hchild, hid⟩) hk hesc),
          fun ℓ α₀ α τ_p_0 τ_p w hu => ?_⟩
        subst hu
        rcases hesc with hk' | ⟨ℓ, hk', -⟩
        · rw [hk] at hk'
          simp [Value.escKind] at hk'
        · rw [hk] at hk'
          simp [Value.escKind] at hk'
    · cases T with
      | nil => exact absurd rfl hT
      | cons e₁ T =>
          have hnotP : ¬ P <+: Q₀ ++ e :: R := fun h' => by
            have := h'.length_le
            rw [hPT] at this
            simp at this; omega
          refine ⟨hob.imp (fun ⟨a, ha, hq⟩ => ⟨a, hwT.hardInitLfts_cons ▸ ha, hq⟩)
            (Value.EscapedAt.back_write hw hr (.inl hnotP) hwT.escKind_cons),
            fun ℓ α₀ α τ_p_0 τ_p w hu => ?_⟩
          obtain ⟨w', rfl⟩ := hwT.mutBorrow_cons hu
          exact hmb _ _ _ _ _ _ rfl
  have hfree₀ := Write.forgetFreeAlong_back_swap hchild hfs hw hr hfree
  obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem₀ hvis₀ hy hct₀ hyc₀
    hcu hfree₀ hfacts.2 hfacts.1
  obtain ⟨w', hw', hf'⟩ := Write.read_fwd_swap_of
    (Q := BC.Forgettable D Δ.toBC Θ Α inside) hw hr hchild
    (fun T x x' hT hx hwx => Write.forgettable_pre hr hsub hvw _ T x x' Α inside hT hx hwx)
    (hy.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
  obtain ⟨y₃, hy₃, hrest'⟩ := hw'.split
  obtain rfl : y₃ = y' := Read.det hy₃ hy'
  obtain ⟨c₃, hc₃, hcw⟩ := Read.cons_iff.mp hrest'
  obtain rfl : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
  refine ⟨R₁, R₂, w', hR, hcw, Α, inside, ?_⟩
  exact hf'

/-- A typed container shows BC none of its children. -/
theorem Value.IsContentContainer.visibleChildAt {y : Value} (hy : y.IsContentContainer)
    (e : PathElem) : y.visibleChildAt e = none := by
  cases y with
  | adt T n cons =>
      cases cons with
      | true => exact absurd hy (by simp [Value.IsContentContainer])
      | false =>
          cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow =>
      cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | _ => exact absurd hy (by simp [Value.IsContentContainer])

/-- **`outer_revealed_covered` across a visible leaf write**: writing, at a path `P` visible in
    its binding, a leaf `nv` that is not a typed container keeps `outer_revealed_covered`: no
    typed container lies above `P` along a visible path, so every typed container of the target
    is off `P`, and so is everything below it. -/
theorem Env.OuterRevealedCoveredAt.write_visibleLeaf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hPv : root.VisibleAlong P)
    (hleaf : ¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
    refine ⟨R₁, R₂, w, hR, hw₁, Α, inside, ?_⟩
    exact hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    obtain ⟨m, hm, hmS⟩ := hy'.split
    have hmn : m = nv := Read.det hm hw.readback
    subst hmn
    cases S with
    | nil => exact hleaf.1 ((Read.det hmS (.base rfl rfl)) ▸ hct)
    | cons e₁ S =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmS
        rw [hleaf.2] at hd
        cases hd
  have hnotpre : ¬ Q₀ <+: P := by
    rintro ⟨S, rfl⟩
    cases S with
    | nil => exact hnotext (by simp)
    | cons e₁ S =>
        obtain ⟨y, y₁, hy, hwS, hwQ⟩ := Write.split hw
        obtain rfl : y₁ = y' := Read.det hwQ.readback hy'
        have hcy : y.IsContentContainer := (hwS.isContentContainer_cons).mp hct
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hPv hy)
        rw [hcy.visibleChildAt] at hc
        cases hc
  have hd : PathElems.Disjoint P Q₀ := ⟨hnotext, hnotpre⟩
  have hy₀ : Read root Q₀ y' := (Write.read_disjoint_value hw hd).mp hy'
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  have hd' : PathElems.Disjoint P (Q₀ ++ e :: R) := hd.append_right (e :: R)
  have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: R) :=
    Write.forgetFreeAlong_back_above hw (fun e' S hS => hd'.1 ⟨e' :: S, hS.symm⟩) hfree
  obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
    h x root Q₀ e R y' c' u' hmem₀ hvis₀ hy₀ hct hyc hu hfree₀ hmb
      (hob.imp_right (Value.EscapedAt.back_write hw hr (.inl hd'.1) rfl))
  refine ⟨R₁, R₂, w, hR, hw₁, Α, inside, ?_⟩
  exact hf

/-- The node relation of a single write of `nv` over `n`: equal nodes, or a node and its image
    through the write below it. -/
private def WriteRel (n nv : Value) (x x' : Value) : Prop :=
  x = x' ∨ ∃ T, Read x T n ∧ Write x T nv x'

private theorem WriteRel.child_back {n nv : Value} (hchild : ∀ e, nv.childAt e = n.childAt e)
    {v v' : Value} {e : PathElem} {c' : Value} (h : WriteRel n nv v v')
    (hc' : v'.childAt e = some c') : ∃ c, v.childAt e = some c ∧ WriteRel n nv c c' := by
  rcases h with rfl | ⟨T, hr, hw⟩
  · exact ⟨c', hc', .inl rfl⟩
  cases T with
  | nil =>
      obtain rfl : n = v := Read.det hr (.base rfl rfl)
      obtain rfl : nv = v' := Read.det hw.readback (.base rfl rfl)
      exact ⟨c', by rw [← hchild]; exact hc', .inl rfl⟩
  | cons e₁ T =>
      by_cases he : e = e₁
      · subst he
        obtain ⟨v₁, v₁', hv₁, hwT, hwe⟩ := Write.split (π₀ := [e]) hw
        obtain ⟨c₁, hc₁, hc₁r⟩ := Read.cons_iff.mp hwe.readback
        have e1 : v₁' = c₁ := Read.det hc₁r (.base rfl rfl)
        have e2 : c₁ = c' := Option.some.inj (hc₁.symm.trans hc')
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hv₁
        have e3 : v₁ = c := Read.det hcr (.base rfl rfl)
        obtain ⟨c₀, hc₀, hrT⟩ := Read.cons_iff.mp hr
        have e4 : c₀ = c := Option.some.inj (hc₀.symm.trans hc)
        exact ⟨c, hc, .inr ⟨T, by rw [← e4]; exact hrT, by rw [← e2, ← e1, ← e3]; exact hwT⟩⟩
      · have hd : PathElems.Disjoint (e₁ :: T) [e] := by
          simp [PathElems.Disjoint, List.cons_prefix_cons, Ne.symm he, he]
        have h₁ := (Write.read_disjoint_value hw hd).mp (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
        obtain rfl : c' = c := Read.det hcr (.base rfl rfl)
        exact ⟨c', hc, .inl rfl⟩

private theorem WriteRel.child_fwd {n nv : Value} (hchild : ∀ e, nv.childAt e = n.childAt e)
    {v v' : Value} {e : PathElem} {c : Value} (h : WriteRel n nv v v')
    (hc : v.childAt e = some c) : ∃ c', v'.childAt e = some c' ∧ WriteRel n nv c c' := by
  rcases h with rfl | ⟨T, hr, hw⟩
  · exact ⟨c, hc, .inl rfl⟩
  cases T with
  | nil =>
      obtain rfl : n = v := Read.det hr (.base rfl rfl)
      obtain rfl : nv = v' := Read.det hw.readback (.base rfl rfl)
      exact ⟨c, by rw [hchild]; exact hc, .inl rfl⟩
  | cons e₁ T =>
      by_cases he : e = e₁
      · subst he
        obtain ⟨v₁, v₁', hv₁, hwT, hwe⟩ := Write.split (π₀ := [e]) hw
        obtain ⟨c₁, hc₁, hc₁r⟩ := Read.cons_iff.mp hwe.readback
        have e1 : v₁' = c₁ := Read.det hc₁r (.base rfl rfl)
        obtain ⟨c₂, hc₂, hcr⟩ := Read.cons_iff.mp hv₁
        have e3 : v₁ = c₂ := Read.det hcr (.base rfl rfl)
        have e2 : c₂ = c := Option.some.inj (hc₂.symm.trans hc)
        obtain ⟨c₀, hc₀, hrT⟩ := Read.cons_iff.mp hr
        have e4 : c₀ = c := Option.some.inj (hc₀.symm.trans hc)
        exact ⟨c₁, hc₁, .inr ⟨T, by rw [← e4]; exact hrT, by rw [← e1, ← e2, ← e3]; exact hwT⟩⟩
      · have hd : PathElems.Disjoint (e₁ :: T) [e] := by
          simp [PathElems.Disjoint, List.cons_prefix_cons, Ne.symm he, he]
        have h₁ := (Write.read_disjoint_value hw hd).mpr (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
        obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp h₁
        obtain rfl : c = c' := Read.det hcr (.base rfl rfl)
        exact ⟨c, hc', .inl rfl⟩

/-- **`outer_revealed_covered` across a view-preserving node swap**: replacing a node `n` by a
    node `nv` with the same children, visible children, forgettability sources, hard initial
    lifetimes, container status, BC view and folds keeps `outer_revealed_covered`, at any
    position. -/
theorem Env.OuterRevealedCovered.swap_same {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hvc : ∀ e, nv.visibleChildAt e = n.visibleChildAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = n.forgetSourceAt e)
    (hhard : nv.hardInitLfts = n.hardInitLfts)
    (hcont : nv.IsContentContainer ↔ n.IsContentContainer) (hto : nv.toBC = n.toBC)
    (hfold : nv.folds = n.folds)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') := by
  have hcov : ∀ {y y' : Value}, WriteRel n nv y y' → y'.IsContentContainer →
      y.IsContentContainer ∧ ∀ e c c', y.childAt e = some c → y'.childAt e = some c' →
        WriteRel n nv c c' → ∀ R w, Read c R w → ∃ w', Read c' R w' ∧ w'.toBC = w.toBC := by
    intro y y' hyy hct
    refine ⟨?_, fun e c c' _ _ hcc R w hrw => ?_⟩
    · rcases hyy with rfl | ⟨T, hrT, hwT⟩
      · exact hct
      cases T with
      | nil =>
          obtain rfl : n = y := Read.det hrT (.base rfl rfl)
          obtain rfl : nv = y' := Read.det hwT.readback (.base rfl rfl)
          exact hcont.mp hct
      | cons e₁ T => exact (hwT.isContentContainer_cons).mp hct
    · rcases hcc with rfl | ⟨T, hrT, hwT⟩
      · exact ⟨w, hrw, rfl⟩
      · exact Write.read_fwd_swap hwT hrT hchild hto hrw
  have hW : Env.hctx Γ (Ω.update i root') = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq (π := ⟨i, P⟩) (.base hl hw rfl) (.base hl hr) hfold)
  refine h.of_rel_hctx (Rel := WriteRel n nv) hhid hW (WriteRel.child_back hchild)
    (WriteRel.child_fwd hchild) ?_ ?_ ?_ ?_ ?_
  · intro v v' e c' hvv hc'
    rcases hvv with rfl | ⟨T, hrT, hwT⟩
    · exact ⟨c', hc'⟩
    cases T with
    | nil =>
        obtain rfl : n = v := Read.det hrT (.base rfl rfl)
        obtain rfl : nv = v' := Read.det hwT.readback (.base rfl rfl)
        exact ⟨c', by rw [← hvc]; exact hc'⟩
    | cons e₁ T =>
        have hv : v'.VisibleAlong [e] := Value.visibleAlong_cons.mpr ⟨c', hc', Value.visibleAlong_nil _⟩
        have hv₀ := (Write.visibleAlong_iff hwT [e] (fun e' S h' => by
          have := congrArg List.length h'
          simp at this)).mp hv
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv₀
        exact ⟨c, hc⟩
  · intro v v' e hvv hfs'
    rcases hvv with rfl | ⟨T, hrT, hwT⟩
    · exact hfs'
    cases T with
    | nil =>
        obtain rfl : n = v := Read.det hrT (.base rfl rfl)
        obtain rfl : nv = v' := Read.det hwT.readback (.base rfl rfl)
        rw [← hfs]; exact hfs'
    | cons e₁ T => exact (hwT.forgetSourceAt_none_cons e).mp hfs'
  · intro v v' hvv
    rcases hvv with rfl | ⟨T, hrT, hwT⟩
    · exact subset_rfl
    cases T with
    | nil =>
        obtain rfl : n = v := Read.det hrT (.base rfl rfl)
        obtain rfl : nv = v' := Read.det hwT.readback (.base rfl rfl)
        rw [hhard]
    | cons e₁ T => rw [hwT.hardInitLfts_cons]
  · intro v v' hvv ℓ α₀ α τ_p_0 τ_p w hv
    rcases hvv with rfl | ⟨T, hrT, hwT⟩
    · subst hv
      simp [Value.hardInitLfts]
    cases T with
    | nil =>
        obtain rfl : n = v := Read.det hrT (.base rfl rfl)
        obtain rfl : nv = v' := Read.det hwT.readback (.base rfl rfl)
        rw [hhard, hv]
        simp [Value.hardInitLfts]
    | cons e₁ T =>
        obtain ⟨w', rfl⟩ := hwT.mutBorrow_cons hv
        simp [Value.hardInitLfts]
  · intro x r' hmem
    rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
    · exact ⟨r', hmem₀, .inl rfl, fun Q₀ y y' _ _ _ hyy hct => hcov hyy hct⟩
    · have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
      subst w₀
      have hr'' : r' = root' := hr'
      subst r'
      exact ⟨root, hmem₀, .inr ⟨P, hr, hw⟩, fun Q₀ y y' _ _ _ hyy hct => hcov hyy hct⟩

end BorrowCheck.LLBCA

end
