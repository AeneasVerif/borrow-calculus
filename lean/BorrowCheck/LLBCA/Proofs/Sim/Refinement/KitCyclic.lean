module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.KitRetypeViews
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicAnchors
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit at a checked cyclic replacement (proof layer)

`reports/bc3-w1-ki-c.md` (KI-c, R-CYC-KIT). `DirectRefine.cyclic` replaces a binding's value `v`
by `v'` with `CyclicRepr (Γ^Ω) v v'`. The relation keeps every position, mutable borrow (with its
metadata) and fold metadata, decreases the BC views (`CyclicRepr.toBC_subtype`), and may turn an
existential-free fold into a constructed ADT ("conversion").

* `phi_fold_exists` and `pmb_anchors_hidden` transfer unconditionally
  (`CyclicRepr.phiFoldExistsV`, `CyclicRepr.pmbAnchorsHidden`).
* Without conversion (`Value.NoConversion v v'`), headers correspond (the BC headers of `v'` are
  headers of `v` with a larger current type, `CyclicRepr.headerAt_back`). -/

/-- No fold of `v` is constructed in `v'`. -/
def Value.NoConversion (v v' : Value) : Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (T' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
    (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime) (φ' : Bool),
    Read v P (.adt T n false αs τs vs ηs ζ φ) → Read v' P (.adt T' n' true αs' τs' vs' ηs' ζ' φ') →
    False

theorem Value.WellFormed.adt_true_flags {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n true αs τs vs ηs ζ φ).WellFormed D Δ Γ Α ad) :
    ηs = [] ∧ ζ = none ∧ φ = false := by
  obtain ⟨T_d, -, -, -, -, -, hcons, -⟩ := h
  exact hcons rfl

theorem Read.adt_field {root : Value} {Q : PathElems} {T : String} {n : Nat} {q : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {c : Value}
    (hr : Read root Q (.adt T n q αs τs vs ηs ζ φ)) (hk : vs[k]? = some c) :
    Read root (Q ++ [.field k]) c :=
  hr.append (Read.cons_iff.mpr ⟨c, hk, .base rfl rfl⟩)

theorem Read.adt_field_inv {root d : Value} {Q : PathElems} {T : String} {n : Nat} {q : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hr : Read root Q (.adt T n q αs τs vs ηs ζ φ)) (hd : Read root (Q ++ [.field k]) d) :
    vs[k]? = some d := by
  obtain ⟨m, hm, hmd⟩ := Read.split hd
  obtain rfl := Read.det hm hr
  obtain ⟨c, hc, hcd⟩ := Read.cons_iff.mp hmd
  obtain rfl := Read.det hcd (.base rfl rfl)
  exact hc

section Cyclic

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx} {v v' : Value}

/-- `phi_fold_exists` across a cyclic representation: a fold keeps its `φ`, and a constructed ADT
    of a well-formed value has `φ = false`. -/
theorem CyclicRepr.phiFoldExistsV (hD : D.WellFormed) (hrel : CyclicRepr D Δ K v v')
    {Γw : LftCtx} {Α : BC.LftSet} {ad : Bool} (hwf' : v'.WellFormed D Δ Γw Α ad)
    (h : Value.PhiFoldExistsV v) : Value.PhiFoldExistsV v' := by
  intro Q T n q hdr τs vs ηs ζ hr'
  obtain ⟨r, hr, hrr⟩ := hrel.read_back hr'
  have hinv := hrr.invert_back
  obtain ⟨q₀, αs₀, cs, ζ₀, φ₀, rfl, -, -, hfl⟩ | ⟨-, -, -, -, -, -, -, -, hφ⟩ := hinv
  case inr => cases hφ
  cases q with
  | false =>
      obtain ⟨-, hφ⟩ := hfl rfl
      subst hφ
      exact h Q T n q₀ αs₀ τs cs ηs ζ₀ hr
  | true =>
      obtain ⟨_, hw⟩ := hwf'.read hr' hD
      exact absurd (Value.WellFormed.adt_true_flags hw).2.2 (by simp)

/-- `pmb_anchors_hidden` across a cyclic representation (`CyclicRepr.anchorsDead`). -/
theorem CyclicRepr.pmbAnchorsHidden (hD : D.WellFormed) (hrel : CyclicRepr D Δ K v v')
    {Γw : LftCtx} {Α : BC.LftSet} {ad : Bool} (hwf' : v'.WellFormed D Δ Γw Α ad)
    {K' : LftCtx} (h : Value.PmbAnchorsHidden K' v) : Value.PmbAnchorsHidden K' v' := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u' hr' hα
  obtain ⟨r, hr, hrr⟩ := hrel.read_back hr'
  have hinv := hrr.invert_back
  obtain ⟨c, rfl, hcc⟩ := hinv
  refine hcc.anchorsDead (fun P T n αs τs vs ηs ζ φ hP => ?_) (h Q ℓ α₀ β τ_p_0 τ_p τ_c c hr hα)
  have hfull : Read v' (Q ++ .deref :: P) (.adt T n true αs τs vs ηs ζ φ) := by
    have h₀ := (hr'.append (Read.cons_iff.mpr ⟨u', (rfl : (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u').childAt .deref = some u'), .base rfl rfl⟩)).append hP
    simpa only [List.append_assoc, List.singleton_append] using h₀
  obtain ⟨_, hw⟩ := hwf'.read hfull hD
  exact (Value.WellFormed.adt_true_flags hw).2.1

/-- A mutable borrow of `v'` is one of `v` with the same metadata and a larger current view. -/
theorem CyclicRepr.mb_back (hD : D.WellFormed) (hrel : CyclicRepr D Δ K v v')
    (hob : CyclicRepr.OrdinaryBases D Δ K v v') (hwv : v.WeakWellFormed D Δ)
    {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (h : Read v' Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ w, Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ CyclicRepr D Δ K w w' ∧
      ∀ Α, BC.Subtype D Δ.toBC K Α w'.toBC w.toBC := by
  obtain ⟨r, hr, hrr⟩ := hrel.read_back h
  have hinv := hrr.invert_back
  obtain ⟨w, rfl, hww⟩ := hinv
  have hrw : Read v (Q ++ [.deref]) w := hr.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hrw' : Read v' (Q ++ [.deref]) w' := h.append (Read.cons_iff.mpr ⟨w', rfl, .base rfl rfl⟩)
  exact ⟨w, hr, hww, fun Α => hww.toBC_subtype (hob.subread hrw hrw') (hwv.read hrw)⟩

/-- Visibility of the upper part of a path up to its folds is kept. -/
theorem CyclicRepr.visibleAlongUpToFolded (hrel : CyclicRepr D Δ K v v') {P : PathElems}
    (hv : v.VisibleAlongUpToFolded P) : v'.VisibleAlongUpToFolded P := by
  induction P generalizing v v' with
  | nil => exact Value.visibleAlongUpToFolded_nil v'
  | cons e P ih =>
      obtain ⟨c, hc, hcP⟩ := Value.visibleAlongUpToFolded_cons.mp hv
      have hr := hrel.upToFoldedChildAt e
      rw [hc] at hr
      generalize hod : v'.upToFoldedChildAt e = od at hr
      cases hr with
      | some hcd => exact Value.visibleAlongUpToFolded_cons.mpr ⟨_, hod, ih hcd hcP⟩

/-- Without conversion, a fold of `v` is a fold of `v'` with the same metadata. -/
theorem CyclicRepr.fold_fwd (hrel : CyclicRepr D Δ K v v') (hnc : Value.NoConversion v v')
    {Q : PathElems} {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : Read v Q (.adt T n false αs τs vs ηs ζ φ)) :
    ∃ ds, Read v' Q (.adt T n false αs τs ds ηs ζ φ) ∧ CyclicReprList D Δ K vs ds := by
  obtain ⟨s, hs, hss⟩ := hrel.read h
  have hinv := hss.invert
  obtain ⟨q', αs', ds, ζ', φ', rfl, hq, hl, hfl⟩ := hinv
  cases q' with
  | true => exact (hnc Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hs).elim
  | false =>
      obtain ⟨rfl, rfl⟩ := hfl rfl
      rcases hq with ⟨-, rfl⟩ | ⟨-, h₁, -⟩
      · exact ⟨ds, hs, hl⟩
      · cases h₁

/-- A fold of `v'` is a fold of `v` with the same metadata. -/
theorem CyclicRepr.fold_back (hrel : CyclicRepr D Δ K v v')
    {Q : PathElems} {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {ds : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : Read v' Q (.adt T n false αs τs ds ηs ζ φ)) :
    ∃ cs, Read v Q (.adt T n false αs τs cs ηs ζ φ) ∧ CyclicReprList D Δ K cs ds := by
  obtain ⟨r, hr, hrr⟩ := hrel.read_back h
  have hinv := hrr.invert_back
  obtain ⟨q, αs₀, cs, ζ₀, φ₀, rfl, hq, hl, hfl⟩ | ⟨-, -, -, hq, -⟩ := hinv
  case inr => cases hq
  obtain ⟨rfl, rfl⟩ := hfl rfl
  rcases hq with ⟨rfl, rfl⟩ | ⟨-, h₁, -⟩
  · exact ⟨cs, hr, hl⟩
  · cases h₁

/-- Without conversion, visibility is reflected. -/
theorem CyclicRepr.visibleAlong_back_nc (hD : D.WellFormed) (hrel : CyclicRepr D Δ K v v')
    (hnc : Value.NoConversion v v') {Γw : LftCtx} (hwf : ∃ Α a, v.WellFormed D Δ Γw Α a)
    {S : PathElems} (h : v'.VisibleAlong S) : v.VisibleAlong S := by
  rcases hrel.visibleAlong_back hD hwf h with hv |
      ⟨S₁, k, S₂, T, n, αs, τs, cs, ζ, φ, c, rfl, hr₁, -, -⟩
  · exact hv
  · obtain ⟨s, hs, hss⟩ := hrel.read hr₁
    have hvis := ((Read.visibleAlong_append hs (.field k :: S₂)).mp h).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hvis
    have hinv := hss.invert
    obtain ⟨q', αs', ds, ζ', φ', rfl, -, -, -⟩ := hinv
    cases q' with
    | false => simp [Value.visibleChildAt] at hd
    | true => exact (hnc S₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr₁ hs).elim

/-- Inside a fold hiding a chain is kept, without conversion. -/
theorem CyclicRepr.insideFoldedHiding_fwd (hrel : CyclicRepr D Δ K v v')
    (hnc : Value.NoConversion v v') {α₀ : Lifetime} {ch : Finset Lifetime} {Q : PathElems}
    (h : v.InsideFoldedHidingIn α₀ ch Q) : v'.InsideFoldedHidingIn α₀ ch Q := by
  obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hr, hη⟩ := h
  obtain ⟨ds, hr', -⟩ := hrel.fold_fwd hnc hr
  exact ⟨Q_f, e, S, T, n, αs, τs, ds, ηs, ζ, φ, hQ, hr', hη⟩

/-- Without conversion, a header of `v` at a mutable borrow of `v'` gives a header of `v'`. -/
theorem CyclicRepr.headerAt_fwd (hrel : CyclicRepr D Δ K v v')
    (hnc : Value.NoConversion v v') {Q : PathElems} {β : Option Lifetime} {P C : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hmb : Read v' Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) (h : v.HeaderAt D Q β P C) :
    ∃ β' P' C', v'.HeaderAt D Q β' P' C' := by
  cases h with
  | visible hv _ _ =>
      exact Value.HeaderAt.of_visible_mutBorrow (hrel.visibleAlong hv) hmb
  | @folded Q_f k R T n αs θ₀ τs vs ηs φ c T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      obtain ⟨ds, hrf', hl⟩ := hrel.fold_fwd hnc hrf
      obtain ⟨d, hd', hcd⟩ := hrel.read (Read.adt_field hrf hk)
      have hk' := Read.adt_field_inv hrf' hd'
      exact ⟨β, P, C, .folded hprojs (hrel.visibleAlongUpToFolded hvf) hrf' hk'
        (hcd.visibleAlong hvR) hd hτf hst⟩

/-- Without conversion, a header of `v'` at a mutable borrow is a header of `v` with a larger
    current type. -/
theorem CyclicRepr.headerAt_back (hD : D.WellFormed) (hrel : CyclicRepr D Δ K v v')
    (hob : CyclicRepr.OrdinaryBases D Δ K v v') {Γw : LftCtx} {Α₀ : BC.LftSet} {ad : Bool}
    (hwfv : v.WellFormed D Δ Γw Α₀ ad) (hnc : Value.NoConversion v v')
    {Q : PathElems} {β : Option Lifetime} {P C' : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hmb : Read v' Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) (h : v'.HeaderAt D Q β P C') :
    ∃ C, v.HeaderAt D Q β P C ∧ ∀ Α, BC.Subtype D Δ.toBC K Α C' C := by
  cases h with
  | visible hv hrd he =>
      obtain rfl := Read.det hrd hmb
      obtain ⟨w, hr, -, hsub⟩ := hrel.mb_back hD hob (hwfv.weak hD) hmb
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at he
      obtain ⟨hβ, hP, hC⟩ := he
      refine ⟨w.toBC, .visible (hrel.visibleAlong_back_nc hD hnc ⟨_, _, hwfv⟩ hv) hr
        (by simp only [Value.toBC, BC.Ty.mutBorrow.injEq]; exact ⟨hβ, hP, trivial⟩), ?_⟩
      rw [← hC]
      exact hsub
  | @folded Q_f k R T n αs θ₀ τs ds ηs φ d T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      obtain ⟨cs, hrf₀, -⟩ := hrel.fold_back hrf
      obtain ⟨c, hc, hcd⟩ := hrel.read_back (Read.adt_field hrf hk)
      have hk₀ := Read.adt_field_inv hrf₀ hc
      obtain ⟨_, hwc⟩ := hwfv.read hc hD
      have hnc' : Value.NoConversion c d := fun S T₁ n₁ αs₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ T₂ n₂ αs₂ τs₂ vs₂ ηs₂
          ζ₂ φ₂ h₁ h₂ => hnc _ T₁ n₁ αs₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ T₂ n₂ αs₂ τs₂ vs₂ ηs₂ ζ₂ φ₂
            (hc.append h₁) ((Read.adt_field hrf hk).append h₂)
      exact ⟨C', .folded hprojs (hrel.visibleAlongUpToFolded_back hvf) hrf₀ hk₀
        (hcd.visibleAlong_back_nc hD hnc' ⟨_, _, hwc⟩ hvR) hd hτf hst,
        fun _ => BC.SubtypeM.reflOld rfl⟩

end Cyclic

/-- **The per-binding kit transfers of a checked cyclic replacement** (R-CYC-KIT). -/
theorem CyclicRepr.kitForms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hlook : Ω.lookup i = some v)
    (hrel : CyclicRepr D Δ (Env.hctx Γ Ω) v v') (hcheck : CheckBinding D Δ Γ Ω i v') :
    (Value.PhiFoldExistsV v → Value.PhiFoldExistsV v') ∧
    (Value.PmbAnchorsHidden (Env.hctx Γ Ω) v → Value.PmbAnchorsHidden (Env.hctx Γ Ω) v') := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD := hwfL.declsWf
  obtain ⟨b, old, hget, hwf', -⟩ := id hcheck
  have hold : old = v := Option.some.inj
    ((by simp only [Env.lookup, hget, Option.map_some] : Ω.lookup i = some old).symm.trans hlook)
  subst old
  exact ⟨hrel.phiFoldExistsV hD hwf', hrel.pmbAnchorsHidden hD hwf'⟩

end BorrowCheck.LLBCA

end
