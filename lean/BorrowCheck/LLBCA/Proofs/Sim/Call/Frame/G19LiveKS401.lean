module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewKS395
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue
public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset

/-!
# The view-less live forms of the caller's frame across a call (round m401B, route O)

`reports/bc3-wB-m401.md`, design `reports/bc3-wI-m397.md` (route O). The body of a call carries,
at every depth and for every tracked escape set, the outer forms of the view-less mutable borrows
with a hidden initial lifetime (`Env.OuterFormsF`, the field `outer` of `Call.Env.KillCarry`). Read
at depth `0` (the caller's frames during the callee) with the escape set `Γ.live \ G` (`G` the
lifetimes from which no anchor pair of the caller's state starts), at the named bindings of the
caller's frame, below the typed containers at visible paths, they are the container facts
`Value.ContainerLiveForms_m401`: such a borrow, off the folded values hiding its initial lifetime
or its anchor chain, has its live form or its initial lifetime reached from the escape set. They
are kept across the restore of the caller's layout (`Value.eraseTypes`, `Value.strictView`), the
visible output store and a change of the environment keeping the anchor pairs. The per-binding
fact of a call is `Call.CallerLiveForms_m401` (fifth conjunct of `Call.CallerFacts`), read by the
CallPtr's `End {γ}` at `G = {γ}` (E1 at the view-less borrows, `Call.g19NoneView_m401`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m401B): `y` is a folded value hiding `α₀` or a lifetime of `ch`. -/
def Value.FoldHidesIn_m401 (α₀ : Lifetime) (ch : Finset Lifetime) (y : Value) : Prop :=
  ∃ (Tau : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    y = .adt Tau n false αs τs υs ηs ζ φ ∧ (α₀ ∈ ηs ∨ ∃ η ∈ ηs, η ∈ ch)

/-- **One step down a path**: the folded values hiding `α₀` or `ch` strictly above `e :: R` in `y`
    are `y` itself or those strictly above `R` in its child at `e`. -/
theorem Value.insideFoldedHidingIn_cons_m401 {α₀ : Lifetime} {ch : Finset Lifetime}
    {y c : Value} {e : PathElem} {R : PathElems} (hc : y.childAt e = some c) :
    y.InsideFoldedHidingIn α₀ ch (e :: R) ↔
      y.FoldHidesIn_m401 α₀ ch ∨ c.InsideFoldedHidingIn α₀ ch R := by
  constructor
  · rintro ⟨Q_f, e', S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    cases Q_f with
    | nil => exact .inl ⟨T, n, αs, τs, υs, ηs, ζ, φ, (Read.det hr (.base rfl rfl)).symm, hη⟩
    | cons q Q =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
        rw [hc] at hc'
        cases hc'
        exact .inr ⟨Q, e', S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr', hη⟩
  · rintro (⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ |
        ⟨Q_f, e', S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩)
    · exact ⟨[], e, R, T, n, αs, τs, υs, ηs, ζ, φ, rfl, .base rfl rfl, hη⟩
    · exact ⟨e :: Q_f, e', S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, Read.cons_iff.mpr ⟨c, hc, hr⟩, hη⟩

/-- A larger chain set, on the lifetimes hidden in the value. -/
theorem Value.InsideFoldedHidingIn.mono_chain_m401 {α₀ : Lifetime} {ch ch' : Finset Lifetime}
    {y : Value} {P : PathElems} (h : y.InsideFoldedHidingIn α₀ ch P)
    (hch : ∀ η ∈ y.hidden, η ∈ ch → η ∈ ch') : y.InsideFoldedHidingIn α₀ ch' P := by
  obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  refine ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr,
    hη.imp_right fun ⟨η, hηs, hc⟩ => ⟨η, hηs, hch η (hr.hidden_subset η ?_) hc⟩⟩
  simp only [Value.hidden]
  exact List.mem_append_left _ hηs

/-- The value-level hiding of every lifetime transported from `Q` in `c` to `P` in `c'` transports
    the hiding of `α₀` or `ch`. -/
theorem Value.InsideFoldedHidingIn.of_along_m401 {α₀ : Lifetime} {ch : Finset Lifetime}
    {c c' : Value} {Q P : PathElems} (h : c.InsideFoldedHidingIn α₀ ch Q)
    (ht : ∀ b, c.InsideFoldedHidingAlong Q b → c'.InsideFoldedHidingAlong P b) :
    c'.InsideFoldedHidingIn α₀ ch P := by
  obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  rcases hη with hη | ⟨η, hηs, hch⟩
  · obtain ⟨Q', e', S', T', n', αs', τs', υs', ηs', ζ', φ', hP', hr', hη'⟩ :=
      ht α₀ ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    exact ⟨Q', e', S', T', n', αs', τs', υs', ηs', ζ', φ', hP', hr', .inl hη'⟩
  · obtain ⟨Q', e', S', T', n', αs', τs', υs', ηs', ζ', φ', hP', hr', hη'⟩ :=
      ht η ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hηs⟩
    exact ⟨Q', e', S', T', n', αs', τs', υs', ηs', ζ', φ', hP', hr', .inr ⟨η, hη', hch⟩⟩

/-- A folded value is kept, with its hidden lifetimes, by a change of the stored types outside the
    typed containers. -/
theorem Value.FoldHidesIn_m401.of_eraseTypes {α₀ : Lifetime} {ch : Finset Lifetime}
    {y y' : Value} (h : y.FoldHidesIn_m401 α₀ ch) (he : y.eraseTypes = y'.eraseTypes) :
    y'.FoldHidesIn_m401 α₀ ch := by
  obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := h
  cases y' with
  | adt T' n' cons αs' τs' υs' ηs' ζ' φ' =>
      cases cons with
      | false =>
          simp only [Value.eraseTypes, Value.adt.injEq] at he
          obtain ⟨rfl, rfl, -, rfl, -, rfl, rfl, rfl, rfl⟩ := he
          exact ⟨T, n, αs, τs', υs, ηs, ζ, φ, rfl, hη⟩
      | true => simp [Value.eraseTypes] at he
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o | bot o _ =>
      cases o with
      | none | some => simp [Value.eraseTypes] at he
  | _ => simp [Value.eraseTypes] at he

/-- A folded value is kept, with its hidden lifetimes, by `Value.strictView`. -/
theorem Value.FoldHidesIn_m401.strictView {α₀ : Lifetime} {ch : Finset Lifetime} {y : Value}
    (h : y.FoldHidesIn_m401 α₀ ch) : y.strictView.FoldHidesIn_m401 α₀ ch := by
  obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := h
  exact ⟨T, n, αs, τs, Values.strictView υs, ηs, ζ, φ, by simp only [Value.strictView], hη⟩

/-- Proof-only (round m401B): below a typed container at a visible path of `root`, every view-less
    mutable borrow whose initial lifetime `α₀` is hidden in `Ω`, outside the folded values hiding
    `α₀` or its anchor chain in `Ω`, has its live form in `K` or `α₀` is in the escape set `E` or
    reached from it in `Ω`. -/
def Value.ContainerLiveForms_m401 (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω : Env)
    (E : Finset Lifetime) (root : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) (e :: R) → α₀ ∈ Ω.hidden →
    HasType D Δ K ∅ w τ_p ∨ α₀ ∈ E ∪ Ω.reach E

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A weaker typing context. -/
theorem Value.ContainerLiveForms_m401.mono {K K' : BC.LftCtx} {Ω : Env} {E : Finset Lifetime}
    {root : Value} (h : root.ContainerLiveForms_m401 D Δ K Ω E) (hle : BC.Ctx.Le K K') :
    root.ContainerLiveForms_m401 D Δ K' Ω E :=
  fun Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr hnh hh =>
    (h Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr hnh hh).imp (HasType.mono hle) id

/-- **A change of the environment** keeping the anchor pairs, hiding no new lifetime, and keeping
    hidden the lifetimes hidden in `root`. -/
theorem Value.ContainerLiveForms_m401.env {K : BC.LftCtx} {Ω Ω' : Env} {E : Finset Lifetime}
    {root : Value} (h : root.ContainerLiveForms_m401 D Δ K Ω E)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hrh : ∀ η ∈ root.hidden, η ∈ Ω'.hidden) : root.ContainerLiveForms_m401 D Δ K Ω' E := by
  intro Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr hnh hh
  refine (h Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr (fun hi => hnh ?_) (hhid _ hh)).imp id
    fun hz => Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl hanc) hz
  exact hi.mono_chain_m401 fun η hη hc =>
    Env.mem_chain_of_anchors hanc hc (hrh η (hy.hidden_subset η hη))

/-- **The container facts across a change of the stored types** outside the typed containers
    (`Value.eraseTypes`; the twin of `Value.ContainerViewKS_m395A.of_eraseTypes`). -/
theorem Value.ContainerLiveForms_m401.of_eraseTypes {K : BC.LftCtx} {Ω : Env}
    {E : Finset Lifetime} {r r' : Value} (h : r.ContainerLiveForms_m401 D Δ K Ω E)
    (he : r.eraseTypes = r'.eraseTypes) : r'.ContainerLiveForms_m401 D Δ K Ω E := by
  let Rel : Value → Value → Prop := fun v v' => v.eraseTypes = v'.eraseTypes
  have hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ Rel c c' :=
    fun hr hc => Value.eraseTypes_childAt hr hc
  have hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c := by
    intro v v' e c' hr hc'
    have hs : (v.visibleChildAt e).isSome := by
      rw [← Value.eraseTypes_visibleChildAt_isSome, hr, Value.eraseTypes_visibleChildAt_isSome,
        hc']
      rfl
    exact Option.isSome_iff_exists.mp hs
  intro Q₀ e R y' c' ℓ α₀ τ_p_0 τ_p w hvis hy' hct' hyc' hr hnh hh
  obtain ⟨y, hy, hyy⟩ := Value.rel_read_back hchild he hy'
  have hct : y.IsContentContainer := by
    rw [← Value.isContentContainer_eraseTypes, hyy, Value.isContentContainer_eraseTypes]
    exact hct'
  have hyc : y.childAt e = some c' := by
    rw [← Value.childAt_eraseTypes_container hct, hyy, Value.childAt_eraseTypes_container hct',
      hyc']
  refine h Q₀ e R y c' ℓ α₀ τ_p_0 τ_p w (Value.rel_visibleAlong_back hchild hvc he hvis) hy hct
    hyc hr (fun hi => hnh ?_) hh
  rcases (Value.insideFoldedHidingIn_cons_m401 hyc).mp hi with hf | hc
  · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inl (hf.of_eraseTypes hyy))
  · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inr hc)

/-- **The container facts across `Value.strictView`** (the twin of
    `Value.ContainerViewKS_m395A.strictView`; the folded values hiding a lifetime are transported by
    `Value.strictView_mutBorrow_hiding`). -/
theorem Value.ContainerLiveForms_m401.strictView {K : BC.LftCtx} {Ω : Env} {E : Finset Lifetime}
    {r : Value} (h : r.ContainerLiveForms_m401 D Δ K Ω E) :
    r.strictView.ContainerLiveForms_m401 D Δ K Ω E := by
  intro Q₀' e R' y' c' ℓ α₀ τ_p_0 τ_p w' hvis' hy' hct' hyc' hr' hnh hh
  obtain ⟨Q₀, y, hy, hnode_y, hvisQ, -, -⟩ := Value.strictView_backRead Q₀' r y' hy'
  obtain ⟨hct, cy, hyc, hcc⟩ : y.IsContentContainer ∧
      ∃ cy, y.childAt e = some cy ∧ (c' = cy ∨ c' = cy.strictView) := by
    rcases hnode_y with rfl | ⟨rfl, hns⟩
    · exact ⟨hct', c', hyc', .inl rfl⟩
    · refine ⟨(Value.strictView_isContentContainer hns).mp hct', ?_⟩
      rcases Value.childAt_strictView hyc' with ⟨cy, hcy, hc⟩ | ⟨ℓ, x, hx, -⟩
      · exact ⟨cy, hcy, hc.symm⟩
      · exact absurd ⟨ℓ, x, hx⟩ hns
  have hfy : ∀ {ch : Finset Lifetime}, y.FoldHidesIn_m401 α₀ ch → y'.FoldHidesIn_m401 α₀ ch := by
    intro ch hf
    rcases hnode_y with rfl | ⟨rfl, -⟩
    · exact hf
    · exact hf.strictView
  rcases hcc with rfl | rfl
  · refine h Q₀ e R' y c' ℓ α₀ τ_p_0 τ_p w' (hvisQ hvis') hy hct hyc hr' (fun hi => hnh ?_) hh
    rcases (Value.insideFoldedHidingIn_cons_m401 hyc).mp hi with hf | hc
    · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inl (hfy hf))
    · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inr hc)
  · obtain ⟨Q, w, hQ, htoBC, ht⟩ := Value.strictView_mutBorrow_hiding hr'
    refine (h Q₀ e Q y cy ℓ α₀ τ_p_0 τ_p w (hvisQ hvis') hy hct hyc hQ (fun hi => hnh ?_)
      hh).imp (fun hk => ?_) id
    · rcases (Value.insideFoldedHidingIn_cons_m401 hyc).mp hi with hf | hc
      · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inl (hfy hf))
      · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inr (hc.of_along_m401 ht))
    · unfold HasType at hk ⊢
      rwa [← htoBC]

/-- **The container facts beside a visible write** (the twin of
    `Value.ContainerViewKS_m395A.write_beside`): writing at a path `Pw` visible in `u_c` leaves,
    for a typed container at a visible path of the result and a child below it off `Pw`, the
    container facts of `u_c` (the container is read in `u_c` at the same path: a write at a
    visible path does not cross a typed container). -/
theorem Value.ContainerLiveForms_m401.write_beside {K : BC.LftCtx} {Ω : Env}
    {E : Finset Lifetime} {u_c v u' : Value} {Pw : PathElems}
    (h : u_c.ContainerLiveForms_m401 D Δ K Ω E) (hvisP : u_c.VisibleAlong Pw)
    (hw : Write u_c Pw v u') {Q₀ R : PathElems} {e : PathElem} {y d : Value}
    (hQ : u'.VisibleAlong Q₀) (hy : Read u' Q₀ y) (hct : y.IsContentContainer)
    (hyd : y.childAt e = some d) (hn : ¬ Pw <+: Q₀ ++ e :: R) :
    ∀ ℓ α₀ τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) (e :: R) → α₀ ∈ Ω.hidden →
      HasType D Δ K ∅ w τ_p ∨ α₀ ∈ E ∪ Ω.reach E := by
  have hQ₀ : u_c.VisibleAlong Q₀ := (hw.visibleAlong_iff Q₀ fun e' S hS =>
    hn ⟨e' :: S ++ e :: R, by rw [hS]; simp⟩).mp hQ
  have hy₀ : Read u_c Q₀ y := by
    rcases hw.read_cases hy with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, hPS, hne, old, hold, hwo⟩
    · exact hs
    · exact absurd ⟨S ++ e :: R, by rw [hS]; simp⟩ hn
    · exfalso
      obtain ⟨e', S', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hold_ct : old.IsContentContainer := (hwo.isContentContainer_cons).mp hct
      obtain ⟨c, hc⟩ := Value.VisibleAlong.visibleChildAt_of_read' (hPS ▸ hvisP) hold
      rw [hold_ct.visibleChildAt] at hc
      cases hc
  exact fun ℓ α₀ τ_p_0 τ_p w hr hnh hh => h Q₀ e R y d ℓ α₀ τ_p_0 τ_p w hQ₀ hy₀ hct hyd hr hnh hh

/-- Proof-only (TRAP #4B): below a typed container at a visible path of `root`, every mutable
    borrow whose view equals its hidden initial lifetime `α₀`, outside the folded values hiding
    `α₀` or its anchor chain in `Ω`, with `α₀` protected in `Γ_out` and outside `Ω.reach F_base`,
    has its kill-step at `some α₀` in `K`. -/
def Value.ContainerSelfViewKS (D : BC.DeclCtx) (Δ : TyVarCtx) (K Γ_out : BC.LftCtx)
    (Ω : Env) (F_base : Finset Lifetime) (root : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R (.mutBorrow ℓ α₀ (some α₀) τ_p_0 τ_p w) →
    ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) (e :: R) →
    α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ_out Ω → α₀ ∉ Ω.reach F_base →
    HasType D Δ (K.killOpt (some α₀)) ∅ w τ_p

theorem Value.ContainerSelfViewKS.mono {K K' Γ_out : BC.LftCtx} {Ω : Env} {F_base : Finset Lifetime}
    {root : Value} (h : root.ContainerSelfViewKS D Δ K Γ_out Ω F_base) (hle : BC.Ctx.Le K K') :
    root.ContainerSelfViewKS D Δ K' Γ_out Ω F_base :=
  fun Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr hnh hh hp hnf =>
    HasType.mono (hle.kill (some α₀))
      (h Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr hnh hh hp hnf)

theorem Value.ContainerSelfViewKS.env {K Γ_out : BC.LftCtx} {Ω Ω' : Env} {F_base : Finset Lifetime}
    {root : Value} (h : root.ContainerSelfViewKS D Δ K Γ_out Ω F_base)
    (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hrh : ∀ η ∈ root.hidden, η ∈ Ω'.hidden) :
    root.ContainerSelfViewKS D Δ K Γ_out Ω' F_base := by
  intro Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr hnh hh hp hnf
  have hanc_fwd : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := fun p hp => (hanc p).mpr hp
  have hanc_bwd : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors := fun p hp => (hanc p).mp hp
  refine h Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hv hy hct hyc hr (fun hi => hnh ?_) (hhid _ hh)
    (Env.reach_mono_of_anchors subset_rfl hanc_bwd hp)
    (fun hrf => hnf (Env.reach_mono_of_anchors subset_rfl hanc_fwd hrf))
  exact hi.mono_chain_m401 fun η hη hc =>
    Env.mem_chain_of_anchors hanc_fwd hc (hrh η (hy.hidden_subset η hη))

theorem Value.ContainerSelfViewKS.of_eraseTypes {K Γ_out : BC.LftCtx} {Ω : Env}
    {F_base : Finset Lifetime} {r r' : Value}
    (h : r.ContainerSelfViewKS D Δ K Γ_out Ω F_base) (he : r.eraseTypes = r'.eraseTypes) :
    r'.ContainerSelfViewKS D Δ K Γ_out Ω F_base := by
  let Rel : Value → Value → Prop := fun v v' => v.eraseTypes = v'.eraseTypes
  have hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ Rel c c' :=
    fun hr hc => Value.eraseTypes_childAt hr hc
  have hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c := by
    intro v v' e c' hr hc'
    have hs : (v.visibleChildAt e).isSome := by
      rw [← Value.eraseTypes_visibleChildAt_isSome, hr, Value.eraseTypes_visibleChildAt_isSome,
        hc']
      rfl
    exact Option.isSome_iff_exists.mp hs
  intro Q₀ e R y' c' ℓ α₀ τ_p_0 τ_p w hvis hy' hct' hyc' hr hnh hh hp hnf
  obtain ⟨y, hy, hyy⟩ := Value.rel_read_back hchild he hy'
  have hct : y.IsContentContainer := by
    rw [← Value.isContentContainer_eraseTypes, hyy, Value.isContentContainer_eraseTypes]
    exact hct'
  have hyc : y.childAt e = some c' := by
    rw [← Value.childAt_eraseTypes_container hct, hyy, Value.childAt_eraseTypes_container hct',
      hyc']
  refine h Q₀ e R y c' ℓ α₀ τ_p_0 τ_p w (Value.rel_visibleAlong_back hchild hvc he hvis) hy hct
    hyc hr (fun hi => hnh ?_) hh hp hnf
  rcases (Value.insideFoldedHidingIn_cons_m401 hyc).mp hi with hf | hc
  · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inl (hf.of_eraseTypes hyy))
  · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inr hc)

theorem Value.ContainerSelfViewKS.strictView {K Γ_out : BC.LftCtx} {Ω : Env}
    {F_base : Finset Lifetime} {r : Value}
    (h : r.ContainerSelfViewKS D Δ K Γ_out Ω F_base) :
    r.strictView.ContainerSelfViewKS D Δ K Γ_out Ω F_base := by
  intro Q₀' e R' y' c' ℓ α₀ τ_p_0 τ_p w' hvis' hy' hct' hyc' hr' hnh hh hp hnf
  obtain ⟨Q₀, y, hy, hnode_y, hvisQ, -, -⟩ := Value.strictView_backRead Q₀' r y' hy'
  obtain ⟨hct, cy, hyc, hcc⟩ : y.IsContentContainer ∧
      ∃ cy, y.childAt e = some cy ∧ (c' = cy ∨ c' = cy.strictView) := by
    rcases hnode_y with rfl | ⟨rfl, hns⟩
    · exact ⟨hct', c', hyc', .inl rfl⟩
    · refine ⟨(Value.strictView_isContentContainer hns).mp hct', ?_⟩
      rcases Value.childAt_strictView hyc' with ⟨cy, hcy, hc⟩ | ⟨ℓ, x, hx, -⟩
      · exact ⟨cy, hcy, hc.symm⟩
      · exact absurd ⟨ℓ, x, hx⟩ hns
  have hfy : ∀ {ch : Finset Lifetime}, y.FoldHidesIn_m401 α₀ ch → y'.FoldHidesIn_m401 α₀ ch := by
    intro ch hf
    rcases hnode_y with rfl | ⟨rfl, -⟩
    · exact hf
    · exact hf.strictView
  rcases hcc with rfl | rfl
  · refine h Q₀ e R' y c' ℓ α₀ τ_p_0 τ_p w' (hvisQ hvis') hy hct hyc hr' (fun hi => hnh ?_) hh hp
      hnf
    rcases (Value.insideFoldedHidingIn_cons_m401 hyc).mp hi with hf | hc
    · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inl (hfy hf))
    · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inr hc)
  · obtain ⟨Q, w, hQ, htoBC, ht⟩ := Value.strictView_mutBorrow_hiding hr'
    have hk := h Q₀ e Q y cy ℓ α₀ τ_p_0 τ_p w (hvisQ hvis') hy hct hyc hQ (fun hi => hnh ?_) hh hp
      hnf
    · unfold HasType at hk ⊢
      rwa [← htoBC]
    · rcases (Value.insideFoldedHidingIn_cons_m401 hyc).mp hi with hf | hc
      · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inl (hfy hf))
      · exact (Value.insideFoldedHidingIn_cons_m401 hyc').mpr (.inr (hc.of_along_m401 ht))

theorem Value.ContainerSelfViewKS.write_beside {K Γ_out : BC.LftCtx} {Ω : Env}
    {F_base : Finset Lifetime} {u_c v u' : Value} {Pw : PathElems}
    (h : u_c.ContainerSelfViewKS D Δ K Γ_out Ω F_base) (hvisP : u_c.VisibleAlong Pw)
    (hw : Write u_c Pw v u') {Q₀ R : PathElems} {e : PathElem} {y d : Value}
    (hQ : u'.VisibleAlong Q₀) (hy : Read u' Q₀ y) (hct : y.IsContentContainer)
    (hyd : y.childAt e = some d) (hn : ¬ Pw <+: Q₀ ++ e :: R) :
    ∀ ℓ α₀ τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some α₀) τ_p_0 τ_p w) →
      ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) (e :: R) →
      α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ_out Ω → α₀ ∉ Ω.reach F_base →
      HasType D Δ (K.killOpt (some α₀)) ∅ w τ_p := by
  have hQ₀ : u_c.VisibleAlong Q₀ := (hw.visibleAlong_iff Q₀ fun e' S hS =>
    hn ⟨e' :: S ++ e :: R, by rw [hS]; simp⟩).mp hQ
  have hy₀ : Read u_c Q₀ y := by
    rcases hw.read_cases hy with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, hPS, hne, old, hold, hwo⟩
    · exact hs
    · exact absurd ⟨S ++ e :: R, by rw [hS]; simp⟩ hn
    · exfalso
      obtain ⟨e', S', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hold_ct : old.IsContentContainer := (hwo.isContentContainer_cons).mp hct
      obtain ⟨c, hc⟩ := Value.VisibleAlong.visibleChildAt_of_read' (hPS ▸ hvisP) hold
      rw [hold_ct.visibleChildAt] at hc
      cases hc
  exact fun ℓ α₀ τ_p_0 τ_p w hr hnh hh hp hnf =>
    h Q₀ e R y d ℓ α₀ τ_p_0 τ_p w hQ₀ hy₀ hct hyd hr hnh hh hp hnf

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- Proof-only (round m401B): **the view-less live forms carried at a named binding `u` of the
    caller's frame after a call made in `Γ` from `Ω`**: for every set `G` of lifetimes from which
    no anchor pair of `Ω` starts, every view-less mutable borrow of `u` below a typed container at
    a visible path, with a hidden initial lifetime, off the folded values hiding it or its anchor
    chain, has its live form in the caller's context after the call, or its initial lifetime is
    in `Γ.live \ G` or reached from it. -/
def CallerLiveForms_m401 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Γ' : BC.LftCtx) (Ω' : Env) (u : Value) : Prop :=
  ∀ G : Finset Lifetime, (∀ p ∈ Ω.anchors, p.1 ∉ G) →
    u.ContainerLiveForms_m401 D Δ (Env.hctx Γ' Ω') Ω' (Γ.live \ G)

end BorrowCheck.LLBCA.Call

end
