module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreValue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreAnch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreKill
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreMembers258
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreRevealed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldSubtype
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2

/-!
# Restoring the caller views before a return

A reveal in a callee renames the layout annotations of the caller frames (`FrameTransport` keeps
their views up to such a renaming, `ViewImage`). Before the callee returns, a Reorg-Subtype in
the callee's context retargets every named binding of the caller's frame (the first frame below
the current one) back to its saved view; the current frame, the frames below the caller, the
initial lifetimes, the hidden lists and the `var` payloads are kept. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-! ### Environments split at their first frame -/

/-- **`outer_prot_forms` at the residual borrows of a layout restoration.** Every outer borrow of
    a layout-restored binding (`Value.layoutKeptBorrow`) is kept from the source binding, so the
    obligation `hresO` of `RetargetedBindings.outerProtForms_of_residualOn` comes from the source's
    `outer_prot_forms` (`Env.OuterProtForms.form_of_keptFrom`), the promise being converted by
    layout equivalence (as in `RetargetedBindings.OuterClassKillStepsOn.of_layout`). -/
theorem outerProtResidual_of_layout {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {S : Finset Nat}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hlay : ∀ i ∈ S, ∀ b v v', Ω.bindings[i]? = some (b, v) → Ω'.bindings[i]? = some (b, v') →
      ∃ w : Value, w.eraseTypes = v.eraseTypes ∧ (v' = w ∨ v' = w.strictView) ∧
        Value.PathLE D v w)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      π'.pos ∈ S → EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') →
      ¬ Ω'.InsideFoldedHidingChain π' α₀ → Ω'.OutsideCurFrame π' → ¬ Ω'.VisiblePath π' →
      α₀ ∈ Ω'.hidden.toFinset → α₀ ∈ Env.prot Γ Ω' → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω' →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, none, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p := by
  intro π' ℓ α₀ τ_p_0 τ_p w' hpos hr hex hout hnv hh hp hfz _
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hu]
    exact BC.Ctx.Le.refl _
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  obtain ⟨hhid, -, -⟩ := hbindings.hiddenWf_selfref (hconsΩ₀ ▸ hinv.hiddenWf)
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
      Read v' P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, v', htgt, hrd⟩
  obtain ⟨⟨b₀, v⟩, hsrc, hb, -⟩ := List.Forall₂.exists_of_getElem?_right hbindings.forall₂ htgt
  simp only at hb
  subst hb
  obtain ⟨w, hew, ht, hpl⟩ := hlay pos hpos b₀ v v' hsrc htgt
  obtain ⟨Q, τ_p_0s, τ_ps, c, hrQ, hvis, hlp, hlc, hH, hNH⟩ := Value.layoutKeptBorrow hew ht hpl hrd
  have hnvis : ¬ Ω.VisiblePath ⟨pos, Q⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    exact hnv ⟨x, v', htgt, hvis.mp hvu⟩
  have hk : Env.KeptFrom Ω Ω' ⟨pos, P'⟩ ⟨ℓ, α₀, none, τ_p_0s, τ_ps, c.toBC⟩ := by
    refine ⟨b₀, v, v', hsrc, htgt, Q, c, hrQ, ?_, rfl, hH, fun hc => ?_⟩
    · cases b₀ with
      | anon => exact .inl rfl
      | named x => exact .inr fun h => hnvis ⟨x, v, hsrc, h⟩
    · obtain ⟨x, u, hu, hiu⟩ := Env.insideFoldedNotHiding_iff_along.mp hc
      change Ω'.bindings[pos]? = _ at hu
      rw [htgt] at hu
      cases hu
      exact .inr (hNH hiu)
  have hmem : (b₀, v) ∈ Ω.bindings := List.mem_of_getElem? hsrc
  obtain ⟨Α', hwn⟩ := (hwal.bindingsWf _ hmem).read hrQ hD
  obtain ⟨-, -, -, hwc, hwp⟩ := hwn
  have hwcBC : c.toBC.WellFormed D Δ.toBC := hwc.toBC.toWF hwc.bcWellFormed.toBC_closed
  have hc := (show Env.OuterProtForms D Δ Γ Ω by
      simpa only [Env.consAnonList_nil] using hinv.outerProtForms).form_of_keptFrom
    hhid hbindings.anchors_eq hle hcur hex hout hh hp hfz hk
  unfold HasType at hc ⊢
  have h₁ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwcBC hlc).2
    (Env.hctx Γ Ω') ∅ .regular).2
  have h₂ := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwp hlp).2
    (Env.hctx Γ Ω') ∅ .regular).1
  exact BC.Subtype.trans (BC.Subtype.trans h₁ hc) h₂

/-- An environment either has no frame, or is its current frame, a `Frame` and its outer frames;
    the outer frames can then be replaced while keeping the current frame. -/
theorem Env.frame_split (Ω : Env) :
    Ω.outFrames.elems = [] ∨
      (Ω.elems = Ω.curFrame.elems ++ .frame :: Ω.outFrames.elems ∧
        ∀ (X : List EnvElem) (U : Finset BC.LftConstraint),
          (Env.mk (Ω.curFrame.elems ++ .frame :: X) U).curFrame = Ω.curFrame ∧
          (Env.mk (Ω.curFrame.elems ++ .frame :: X) U).outFrames = ⟨X, ∅⟩) := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => exact .inl rfl
      | cons e rest ih =>
          cases e with
          | frame => exact .inr ⟨rfl, fun X _ => ⟨rfl, rfl⟩⟩
          | binding b v =>
              rcases ih with h | ⟨he, hX⟩
              · exact .inl h
              · refine .inr ⟨?_, fun X U' => ?_⟩
                · change EnvElem.binding b v :: rest =
                    (EnvElem.binding b v :: (Env.mk rest U).curFrame.elems) ++
                      .frame :: (Env.mk rest U).outFrames.elems
                  rw [List.cons_append, ← he]
                · obtain ⟨hc, ho⟩ := hX X U'
                  constructor
                  · change Env.mk (EnvElem.binding b v ::
                        (Env.mk ((Env.mk rest U).curFrame.elems ++ .frame :: X) U').curFrame.elems) ∅ =
                      Env.mk (EnvElem.binding b v :: (Env.mk rest U).curFrame.elems) ∅
                    rw [hc]
                  · exact ho

/-- Elements related pointwise: frames to frames, bindings by `R`. -/
def ElemRel (R : Binder × Value → Binder × Value → Prop) (e e' : EnvElem) : Prop :=
  (e = .frame ∧ e' = .frame) ∨ ∃ q q', e = .binding q.1 q.2 ∧ e' = .binding q'.1 q'.2 ∧ R q q'

theorem elemRel_iff {R : Binder × Value → Binder × Value → Prop} :
    ∀ {E E' : List EnvElem}, List.Forall₂ (ElemRel R) E E' ↔
      (Env.mk E ∅).frames = (Env.mk E' ∅).frames ∧
        List.Forall₂ R (Env.mk E ∅).bindings (Env.mk E' ∅).bindings
  | [], [] => ⟨fun _ => ⟨rfl, .nil⟩, fun _ => .nil⟩
  | [], e' :: E' => by
      constructor
      · intro h
        cases h
      · rintro ⟨hf, -⟩
        simp [Env.frames] at hf
  | e :: E, [] => by
      constructor
      · intro h
        cases h
      · rintro ⟨hf, -⟩
        simp [Env.frames] at hf
  | e :: E, e' :: E' => by
      have ih := elemRel_iff (R := R) (E := E) (E' := E')
      constructor
      · intro h
        cases h with
        | cons hh ht =>
            obtain ⟨hf, hb⟩ := ih.mp ht
            rcases hh with ⟨rfl, rfl⟩ | ⟨q, q', rfl, rfl, hq⟩
            · exact ⟨by simpa [Env.frames] using hf, hb⟩
            · exact ⟨by simpa [Env.frames] using hf, .cons hq hb⟩
      · rintro ⟨hf, hb⟩
        cases e with
        | frame =>
            cases e' with
            | frame =>
                exact .cons (.inl ⟨rfl, rfl⟩) (ih.mpr ⟨by simpa [Env.frames] using hf, hb⟩)
            | binding => simp [Env.frames] at hf
        | binding b v =>
            cases e' with
            | frame => simp [Env.frames] at hf
            | binding b' v' =>
                cases hb with
                | cons hq ht =>
                    exact .cons (.inr ⟨(b, v), (b', v'), rfl, rfl, hq⟩)
                      (ih.mpr ⟨by simpa [Env.frames] using hf, ht⟩)

private theorem forall₂_mem_right {A B : Type} {R : A → B → Prop} :
    ∀ {xs : List A} {ys : List B}, List.Forall₂ R xs ys →
      List.Forall₂ (fun x y => R x y ∧ y ∈ ys) xs ys
  | _, _, .nil => .nil
  | _, _, .cons h t =>
      .cons ⟨h, List.mem_cons_self ..⟩ ((forall₂_mem_right t).imp fun _ _ hxy =>
        ⟨hxy.1, List.mem_cons_of_mem _ hxy.2⟩)

private theorem toBC_cons {b : Binder} {v v' : Value} {E E' : List EnvElem}
    (hto : b ≠ .anon → v'.toBC = v.toBC) (ih : (Env.mk E' ∅).toBC = (Env.mk E ∅).toBC) :
    (Env.mk (.binding b v' :: E') ∅).toBC = (Env.mk (.binding b v :: E) ∅).toBC := by
  simp only [Env.toBC, Env.curFrame, bindingsToBC] at ih ⊢
  cases b with
  | anon => simpa [Env.bindings] using ih
  | named x =>
      have := hto (by simp)
      simp only [Env.bindings, List.takeWhile_cons] at ih ⊢
      simp only [ite_true, List.filterMap_cons, this]
      simpa using ih

private theorem curFrame_length_of_elemRel {R : Binder × Value → Binder × Value → Prop} :
    ∀ {E E' : List EnvElem}, List.Forall₂ (ElemRel R) E E' →
      (Env.mk E' ∅).curFrame.bindings.length = (Env.mk E ∅).curFrame.bindings.length
  | _, _, .nil => rfl
  | _, _, .cons hh ht => by
      have ih := curFrame_length_of_elemRel ht
      rcases hh with ⟨rfl, rfl⟩ | ⟨q, q', rfl, rfl, -⟩
      · rfl
      · change (Env.mk _ ∅).curFrame.bindings.length + 1 = (Env.mk _ ∅).curFrame.bindings.length + 1
        rw [ih]

/-! ### One binding -/

/-- A view and its image along a renaming fixing its lifetimes are layout-equivalent. -/
theorem ViewImage.layoutEquivalent {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {τ τ' : BC.Ty} (h : ViewImage τ τ') (hw : τ'.WellFormedLayout D Δ) :
    BC.Ty.LayoutEquivalent D τ' τ := by
  obtain ⟨f, hf, rfl⟩ := h
  have hwτ : τ.WellFormedLayout D Δ := by
    refine hw.of_substLifetimes_eq hD (fun _ => BC.Lifetime.static) ?_
    rw [BorrowCheck.BC.Ty.substLifetimes_comp]
    rfl
  have h := BC.Ty.layoutEquivalent_substLifetimes_agree hD (τ.size + 1) τ
    (Nat.lt_succ_self _) hwτ f id (fun a ha => hf a ha)
  rwa [BorrowCheck.BC.Ty.substLifetimes_id] at h

/-- Proof-only: the binding `q'` retargets the binding `q` of `Ω` (in the context `Γ`) and keeps
    its binder, hidden list, lifetimes, initial lifetimes, anchors and `var` payloads. -/
def KeptBinding (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (q q' : Binder × Value) : Prop :=
  q'.1 = q.1 ∧ BindingRetargets D Δ Γ Ω q q' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) ∅ Λ q.2 q'.2) ∧
    q'.2.hidden = q.2.hidden ∧ q'.2.toBC.lifetimes = q.2.toBC.lifetimes ∧
    q'.2.initLfts = q.2.initLfts ∧ (q.2.AnchorsHidden → q'.2.AnchorsHidden) ∧
    (∀ {P name x}, Read q'.2 P (.var name x) → ∃ P', Read q.2 P' (.var name x)) ∧
    q'.2.eraseTypes = q.2.eraseTypes ∧ Value.PathLE D q.2 q'.2

/-- The last conjunct of a kept binding, in the form the layout lemmas read (the target is its
    own relaid value: `.inl`). -/
theorem KeptBinding.layout {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {q q' : Binder × Value} (h : KeptBinding D Δ Γ Ω q q') :
    ∃ w : Value, w.eraseTypes = q.2.eraseTypes ∧ (q'.2 = w ∨ q'.2 = w.strictView) ∧
      Value.PathLE D q.2 w :=
  ⟨q'.2, h.2.2.2.2.2.2.2.2.1, .inl rfl, h.2.2.2.2.2.2.2.2.2⟩

mutual
/-- Erasing the stored types keeps the unreserved reserved loans. -/
theorem Value.resFalseLoans_eraseTypes : ∀ v : Value, v.eraseTypes.resFalseLoans = v.resFalseLoans
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none
  | .resBorrow .. | .activatedResBorrow .. | .cyclicResBorrow .. | .activatedResLoan ..
  | .bot none _ | .fnPtr .. => by
      simp only [Value.eraseTypes, Value.resFalseLoans]
  | .mutBorrow _ _ _ _ _ c | .fakeMutLoan _ c | .shrLoan _ _ _ c | .box c
  | .virtualMutLoan _ _ c _ _ | .cyclicResLoan _ _ _ _ _ _ _ c | .bot (some c) _
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c)
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseTypes, Value.resFalseLoans, Value.resFalseLoans_eraseTypes c]
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => by
      simp only [Value.eraseTypes, Value.resFalseLoans, Value.resFalseLoans_eraseTypes c]
  | .tuple vs | .variants _ _ _ vs _ => by
      simp only [Value.eraseTypes, Value.resFalseLoans, Values.resFalseLoans_eraseTypes vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false => simp only [Value.eraseTypes, Value.resFalseLoans]
      | true => simp only [Value.eraseTypes, Value.resFalseLoans, Values.resFalseLoans_eraseTypes vs]

theorem Values.resFalseLoans_eraseTypes :
    ∀ vs : List Value, Values.resFalseLoans (Values.eraseTypes vs) = Values.resFalseLoans vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseTypes, Values.resFalseLoans, Value.resFalseLoans_eraseTypes v,
        Values.resFalseLoans_eraseTypes vs]
end

/-- A kept binding keeps its unreserved reserved loans: the same erasure. -/
theorem KeptBinding.resKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {q q' : Binder × Value} (h : KeptBinding D Δ Γ Ω q q') : q.2.ResKept q'.2 := fun r hr => by
  rw [← Value.resFalseLoans_eraseTypes q'.2, h.2.2.2.2.2.2.2.2.1, Value.resFalseLoans_eraseTypes]
  exact hr

/-- The facts the simulation invariant gives about a binding. -/
private theorem binding_facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {q : Binder × Value} (hq : q ∈ Ω.bindings) :
    q.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ∧ q.2.AllValidLifetimes (Env.hctx Γ Ω) ∧
      q.2.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω ∧
      q.2.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hq
  have hread : EnvRead Ω ⟨i, []⟩ q.2 :=
    EnvRead.base (by
      unfold Env.lookup
      rw [hget]
      rfl) (Read.base rfl rfl)
  exact ⟨hwf.bindingsWf q hq,
    Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive q hq)),
    hwf.mutBorrowLinked_hctx_of_envRead hread,
    hwf.sharedBorrowLinked_hctx_of_envRead hread⟩

/-- The hidden lifetimes of a binding of `Ω` are live in `Env.hctx Γ Ω`. -/
private theorem binding_hiddenLive {Ω : Env} {q : Binder × Value} (hq : q ∈ Ω.bindings)
    (Γ : BC.LftCtx) : q.2.HiddenLive (Env.hctx Γ Ω) :=
  fun η hη => (Env.hctx_live_mem_iff Γ Ω η).2
    (Or.inr (by rw [Env.hidden]; exact List.mem_flatMap.mpr ⟨q, hq, hη⟩))

theorem KeptBinding.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {q : Binder × Value} (hq : q ∈ Ω.bindings) :
    KeptBinding D Δ Γ Ω q q := by
  obtain ⟨hwt, hal, hmb, hsb⟩ := binding_facts hinv hq
  exact ⟨rfl, ⟨rfl, fun _ h => h, .refl rfl, hal, hwt,
      hwt.mutLoanLinked (hD := hinv.core.wellFormedAndLive.declsWf), hmb, hsb, Value.ACKept.refl _⟩,
    fun _ => .refl rfl, rfl, rfl, rfl, id, fun hr => ⟨_, hr⟩, rfl, Value.PathLE.refl D q.2⟩

/-- Proof-only: `q'` is the binding `q` of an outer frame, restored to the view of its saved
    binding `p`. -/
def RestoredBinding (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (ρ : Lifetime → Lifetime) (p q q' : Binder × Value) : Prop :=
  KeptBinding D Δ Γ Ω q q' ∧ NamedImageR ρ p q' ∧ (q.1 ≠ .anon → q'.2.toBC = p.2.toBC)

theorem exists_restoredBinding {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {ρ : Lifetime → Lifetime} {p q : Binder × Value} (hq : q ∈ Ω.bindings)
    (hpq : NamedImageR ρ p q) :
    ∃ q', RestoredBinding D Δ Γ Ω ρ p q q' := by
  obtain ⟨hwt, hal, hmb, hsb⟩ := binding_facts hinv hq
  obtain ⟨b, v⟩ := q
  by_cases hb : b = .anon
  · subst hb
    exact ⟨(.anon, v), KeptBinding.refl hinv hq, ⟨hpq.1, fun h => absurd hpq.1 h⟩,
      fun h => absurd rfl h⟩
  · obtain ⟨hview, hinit⟩ := hpq.2 (hpq.1 ▸ hb)
    have hle := hview.layoutEquivalent hD hwt.bcWellFormed.toBC_layout
    obtain ⟨t, hs, hto, hvt, hwt', hml, hmb', hsb', hi, hh, ha, hvar, w, hew, ht, hpl⟩ :=
      Value.restoreLayout hD hwt hal hmb hsb hle (binding_hiddenLive hq Γ)
    subst ht
    refine ⟨(b, t), ⟨rfl, ⟨rfl, fun h => absurd h hb, hs _, hvt, hwt', hml, hmb', hsb',
      Value.acKept_of_eraseTypes hew⟩, hs, hh, ?_, hi, ha, hvar, hew, hpl⟩, ⟨hpq.1, fun _ => ⟨ViewImage.of_eq hto, hi.trans hinit⟩⟩,
      fun _ => hto⟩
    simp only
    rw [hto]
    exact (BC.Ty.lifetimes_eq_of_skel hview.skel).symm

/-- Every binding of an outer frame is kept, given its membership. -/
private theorem kept_refl_of_elemRel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {R : Binder × Value → Binder × Value → Prop}
    (hR : ∀ p q, R p q → q ∈ Ω.bindings) :
    ∀ {S E : List EnvElem}, List.Forall₂ (ElemRel R) S E →
      List.Forall₂ (ElemRel (KeptBinding D Δ Γ Ω)) E E
  | _, _, .nil => .nil
  | _, _, .cons hh ht => by
      refine .cons ?_ (kept_refl_of_elemRel hinv hR ht)
      rcases hh with ⟨-, rfl⟩ | ⟨p, q, -, rfl, hpq⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨q, q, rfl, rfl, KeptBinding.refl hinv (hR p q hpq)⟩

/-- Restoring the bindings of the first frame of a list of elements, keeping the next frames. -/
private theorem exists_elems_cur {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {ρ : Lifetime → Lifetime} :
    ∀ {S E : List EnvElem},
      List.Forall₂ (ElemRel fun p q => NamedImageR ρ p q ∧ q ∈ Ω.bindings) S E →
      ∃ E', List.Forall₂ (ElemRel (NamedImageR ρ)) S E' ∧
        List.Forall₂ (ElemRel (KeptBinding D Δ Γ Ω)) E E' ∧
        (Env.mk E' ∅).toBC = (Env.mk S ∅).toBC ∧ (Env.mk E' ∅).afterCurFrame = (Env.mk E ∅).afterCurFrame
  | _, _, .nil => ⟨[], .nil, .nil, rfl, rfl⟩
  | _, _, .cons hh ht => by
      rcases hh with ⟨rfl, rfl⟩ | ⟨p, q, rfl, rfl, hpq, hq⟩
      · exact ⟨.frame :: _, .cons (.inl ⟨rfl, rfl⟩) (ht.imp fun _ _ h => h.imp id
            fun ⟨p, q, h₁, h₂, h₃⟩ => ⟨p, q, h₁, h₂, h₃.1⟩),
          .cons (.inl ⟨rfl, rfl⟩) (kept_refl_of_elemRel hinv (fun _ _ h => h.2) ht), rfl, rfl⟩
      · obtain ⟨E', h₁, h₂, hto, haf⟩ := exists_elems_cur hD hinv ht
        obtain ⟨q', hk, hni, hview⟩ := exists_restoredBinding hD hinv hq hpq
        refine ⟨.binding q'.1 q'.2 :: E', .cons (.inr ⟨p, q', rfl, rfl, hni⟩) h₁,
          .cons (.inr ⟨q, q', rfl, rfl, hk⟩) h₂, ?_, haf⟩
        have hb : q'.1 = p.1 := hni.1.symm
        obtain ⟨b, t⟩ := q'
        obtain ⟨b₀, u⟩ := p
        simp only at hb ⊢
        subst hb
        exact toBC_cons (fun hb => hview (by rw [← hpq.1]; exact hb)) hto

/-! ### The restore -/

private theorem forall₂_exists_left {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) {y : B} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | @cons x y' xs ys hxy _ ih =>
      rcases List.mem_cons.mp hy with he | ht
      · subst he
        exact ⟨x, List.mem_cons_self .., hxy⟩
      · obtain ⟨z, hz, hr⟩ := ih ht
        exact ⟨z, List.mem_cons_of_mem _ hz, hr⟩

private theorem retargetedBindings_of_kept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (KeptBinding D Δ Γ Ω) xs ys → ∀ Λ, RetargetedBindings D Δ Γ Ω Λ xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, _ => .cons h.2.1 (h.2.2.1 _) (retargetedBindings_of_kept t _)

private theorem bindings_frame_append (cur X : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (cur ++ .frame :: X) U).bindings = (Env.mk cur ∅).bindings ++ (Env.mk X ∅).bindings := by
  simp only [Env.bindings, List.filterMap_append, List.filterMap_cons]

private theorem frames_frame_append (cur X : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (cur ++ .frame :: X) U).frames = (Env.mk cur ∅).frames ++ true :: (Env.mk X ∅).frames := by
  simp only [Env.frames, List.map_append, List.map_cons]

/-- **Restoring the views of the caller frames.** In a callee whose outer frames are the saved
    caller frames up to their layout annotations (`FrameTransport`), a Reorg-Subtype keeping the
    current frame, the hidden lifetimes and the frames below the caller restores the exact saved
    view of the caller. -/
theorem Env.restoreCallerLayout {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {saved Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {F : Finset Lifetime} (hframe : FrameTransportOn F saved Ω.outFrames) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Ω'.curFrame = Ω.curFrame ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      FrameTransportOn F saved Ω'.outFrames ∧ Ω'.outFrames.toBC = saved.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧ Ω'.upConstraints = Ω.upConstraints ∧
      Ω'.outFrames.curFrame.bindings.length = Ω.outFrames.curFrame.bindings.length ∧
      Ω'.outFrames.afterCurFrame = Ω.outFrames.afterCurFrame ∧
      (∀ x r', (BC.Binder.named x, r') ∈ Ω'.outFrames.bindings →
        ∃ r w, (BC.Binder.named x, r) ∈ Ω.outFrames.bindings ∧ w.eraseTypes = r.eraseTypes ∧
          (r' = w ∨ r' = w.strictView)) ∧
      ∀ {Γ₀ : BC.LftCtx},
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  rcases Env.frame_split Ω with hno | ⟨hsplit, hX⟩
  · have hs : saved.elems = [] := by
      have hf := hframe.frames
      simp only [Env.frames, hno, List.map_nil, List.map_eq_nil_iff] at hf
      exact hf
    refine ⟨Ω, .refl, rfl, hinv, hframe, ?_, rfl, rfl, rfl, rfl, rfl,
      fun x r' hm => ⟨r', r', hm, rfl, .inl rfl⟩, fun h => h⟩
    simp [Env.toBC, Env.curFrame, Env.bindings, hno, hs]
  · obtain ⟨ρ, hρ, hb₀⟩ := hframe.bindings
    have hal : List.Forall₂ (ElemRel fun p q => NamedImageR ρ p q ∧ q ∈ Ω.bindings)
        saved.elems Ω.outFrames.elems := by
      refine elemRel_iff.mpr ⟨hframe.frames, (forall₂_mem_right hb₀).imp ?_⟩
      intro p q hpq
      refine ⟨hpq.1, ?_⟩
      rw [Env.bindings_eq_curFrame_append, ← Env.outFrames_bindings]
      exact List.mem_append_right _ hpq.2
    obtain ⟨E', h₁, h₂, hto', haf⟩ := exists_elems_cur hD hinv hal
    obtain ⟨hfS, hbS⟩ := elemRel_iff.mp h₁
    obtain ⟨hfE, hbE⟩ := elemRel_iff.mp h₂
    obtain ⟨hcur', hout'⟩ := hX E' Ω.upConstraints
    have hΩ : Ω = Env.mk (Ω.curFrame.elems ++ .frame :: Ω.outFrames.elems) Ω.upConstraints := by
      cases Ω with
      | mk es U =>
          simp only [Env.mk.injEq, and_true]
          exact hsplit
    have hbΩ : Ω.bindings = Ω.curFrame.bindings ++ Ω.outFrames.bindings := by
      conv_lhs => rw [hΩ]
      exact bindings_frame_append _ _ _
    have hbΩ' : (Env.mk (Ω.curFrame.elems ++ .frame :: E') Ω.upConstraints).bindings =
        Ω.curFrame.bindings ++ (Env.mk E' ∅).bindings := bindings_frame_append _ _ _
    have hframes : Ω.frames = (Env.mk (Ω.curFrame.elems ++ .frame :: E') Ω.upConstraints).frames := by
      conv_lhs => rw [hΩ]
      rw [frames_frame_append, frames_frame_append, hfE]
    have hcurMem : ∀ q ∈ Ω.curFrame.bindings, q ∈ Ω.bindings := fun q hq => by
      rw [hbΩ]
      exact List.mem_append_left _ hq
    have hkept : List.Forall₂ (KeptBinding D Δ Γ Ω) Ω.bindings
        (Env.mk (Ω.curFrame.elems ++ .frame :: E') Ω.upConstraints).bindings := by
      rw [hbΩ', hbΩ]
      refine List.rel_append ?_ hbE
      exact List.forall₂_same.mpr fun q hq => KeptBinding.refl hinv (hcurMem q hq)
    set Ω' := Env.mk (Ω.curFrame.elems ++ .frame :: E') Ω.upConstraints with hΩ'
    have hhid : Ω'.hidden = Ω.hidden :=
      hidden_eq_of_forall₂ (hkept.imp fun _ _ h => h.2.2.2.1)
    have hhw := hinv.hiddenWf
    have hhidden' : Env.HiddenWf Γ Ω' := by
      refine ⟨hhid ▸ hhw.1, hhid ▸ hhw.2.1, fun x t hxt => ?_, fun b t hbt => ?_⟩
      · obtain ⟨q, hq, hk⟩ := forall₂_exists_left hkept hxt
        rw [hhid, hk.2.2.2.2.1]
        have hb : q = (BC.Binder.named x, q.2) := Prod.ext hk.1.symm rfl
        exact hhw.2.2.1 x q.2 (hb ▸ hq)
      · obtain ⟨q, hq, hk⟩ := forall₂_exists_left hkept hbt
        exact hk.2.2.2.2.2.2.1 (hhw.2.2.2 q.1 q.2 hq)
    have hfrozen : Env.RetargetOut_m166A Ω Ω' := by
      intro x v' hp
      have hr : List.Forall₂ (fun p q : Binder × Value =>
          p.1 = q.1 ∧ (p.1 ≠ .anon →
            q.2.toBC.lifetimes ∪ q.2.initLfts ⊆ p.2.toBC.lifetimes ∪ p.2.initLfts ∧
              p.2.AnchStep_m155I q.2))
          Ω.bindings Ω'.bindings :=
        hkept.imp fun q q' hk => ⟨hk.1.symm, fun _ => ⟨by rw [hk.2.2.2.2.1, hk.2.2.2.2.2.1],
          let ⟨_, hew, hr', _⟩ := hk.layout; Value.AnchStep_m155I.layout_m166A hew hr'⟩⟩
      obtain ⟨⟨b, w⟩, hmem, hb, hsub⟩ := forall₂_exists_left (related_outFrames hframes hr).2 hp
      simp only at hb
      subst hb
      obtain ⟨hsub', hstep⟩ := hsub (by simp)
      exact ⟨w, hmem, hsub', hstep⟩
    have hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings :=
      retargetedBindings_of_kept hkept _
    have horc : Env.OuterRevealedCovered D Δ Γ Ω' := by
      refine Env.OuterRevealedCovered.of_revealedCovered fun x r' hmem => ?_
      rw [hout'] at hmem
      obtain ⟨q, hq, hk⟩ := forall₂_exists_left hbE hmem
      have hq' : (BC.Binder.named x, q.2) ∈ Ω.outFrames.bindings := by
        have hb : q = (BC.Binder.named x, q.2) := Prod.ext hk.1.symm rfl
        exact hb ▸ hq
      have hw := ((hinv.outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ Ω).revealedCovered
        hq').of_eraseTypes hk.2.2.2.2.2.2.2.2.1.symm
      simp only [Env.hctx_congr (Γ := Γ) (Ω₁ := Ω') (Ω₂ := Ω) (fun a => by rw [hhid])
        (fun p => by rw [RetargetedBindings.anchors_eq hbindings]) rfl]
      rw [hhid]
      exact hw
    have hkeptAt : ∀ {i : Nat} {q q' : Binder × Value}, Ω.bindings[i]? = some q →
        Ω'.bindings[i]? = some q' → KeptBinding D Δ Γ Ω q q' :=
      fun hq hq' => List.Forall₂.rel_of_getElem? hkept hq hq'
    have hlen : Ω'.bindings.length = Ω.bindings.length := hkept.length_eq.symm
    have hrest : ∀ i ∉ Finset.range Ω.bindings.length, Ω'.bindings[i]? = Ω.bindings[i]? := by
      intro i hi
      have hi' : Ω.bindings.length ≤ i := by simpa using hi
      rw [List.getElem?_eq_none_iff.mpr hi', List.getElem?_eq_none_iff.mpr (hlen ▸ hi')]
    have hder : ∀ i ∈ Finset.range Ω.bindings.length, ∀ q q', Ω.bindings[i]? = some q →
        Ω'.bindings[i]? = some q' → q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2 := by
      intro i _ q q' hq hq'
      have hk := hkeptAt hq hq'
      obtain ⟨w, hew, hr', -⟩ := hk.layout
      exact ⟨Value.FoldFieldsKept.of_eraseTypes hew hr', hk.resKept⟩
    have houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω'
        (Finset.range Ω.bindings.length) :=
      RetargetedBindings.OuterClassKillStepsOn.of_layout hbindings hinv (by rw [hcur'])
        fun i _ b v v' hq hq' => (hkeptAt hq hq').layout
    have hlay : ∀ i ∈ Finset.range Ω.bindings.length, ∀ b v v', Ω.bindings[i]? = some (b, v) →
        Ω'.bindings[i]? = some (b, v') → ∃ w : Value, w.eraseTypes = v.eraseTypes ∧
          (v' = w ∨ v' = w.strictView) ∧ Value.PathLE D v w :=
      fun i _ b v v' hq hq' => (hkeptAt hq hq').layout
    have hdo : Env.OuterProtForms D Δ Γ Ω' :=
      hbindings.outerProtForms_of_residualOn hD
        (fun p hp => UnfoldedClean.of_wellFormed hD
          (hinv.core.wellFormedAndLive.bindingsWf p (by simpa [Env.consAnonList] using hp)))
        (fun hm hb => by simpa only [Env.consAnonList_nil] using
          hinv.core.anonDroppable (by simpa [Env.consAnonList] using hm) hb)
        (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
        (fun a ha => by rw [hhid] at ha; exact ha) (by rw [hcur'])
        (Finset.range Ω.bindings.length) hrest
        (outerProtResidual_of_layout hbindings hinv (by rw [hcur']) hlay)
    /- the landing clauses: every binding is its relaid value (round m227A, plan P2 of m225I) -/
    have hlayL : ∀ (i : Nat) (b : BC.Binder) (v' : Value), Ω'.bindings[i]? = some (b, v') →
        ∃ v, Ω.bindings[i]? = some (b, v) ∧ v'.eraseTypes = v.eraseTypes ∧ Value.PathLE D v v' := by
      intro i b v' hq'
      obtain ⟨q, hq, -⟩ := List.Forall₂.exists_of_getElem?_right hkept hq'
      have hk := hkeptAt hq hq'
      obtain ⟨b₀, v⟩ := q
      have hb : b = b₀ := hk.1
      subst hb
      exact ⟨v, hq, hk.2.2.2.2.2.2.2.2⟩
    have hcurL : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by rw [hcur']
    have hchL : ∀ a, Env.chain Ω' a = Env.chain Ω a :=
      Env.chain_congr_m227A hhid (RetargetedBindings.anchors_eq hbindings)
    have hup' : Env.UpWf Γ Ω' :=
      Env.UpWf.of_congr (Ω₁ := Ω) (Ω₂ := Ω')
        (by simpa only [Env.consAnonList_nil] using hinv.upWf)
        (Finset.Subset.refl _)
        (fun c hc => by rw [hhid]; exact List.mem_toFinset.mp (hinv.upWf.1 c hc).1)
        (fun c hc => (hinv.upWf.1 c hc).2)
        (fun _ _ _ h => h)
        (fun x v' hb β hβ => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
          obtain ⟨q, hq, hk⟩ := List.Forall₂.exists_of_getElem?_right hkept hi
          have hqn : q = (BC.Binder.named x, q.2) := Prod.ext hk.1.symm rfl
          exact ⟨x, q.2, hqn ▸ List.mem_of_getElem? hq, hk.2.2.2.2.1 ▸ hβ⟩)
        (fun β hβ c hc hr =>
          hinv.upWf.2.2 β hβ c hc
            (Env.reach_mono_of_anchors subset_rfl
              (fun p hp => by rwa [RetargetedBindings.anchors_eq hbindings] at hp) hr))
    obtain ⟨-, hval', -⟩ := RetargetedBindings.hiddenWf_selfref
      (show Env.HiddenWf Γ Ω from hinv.hiddenWf) hbindings
    have hres' : BindingsResKept Ω.bindings Ω'.bindings := hkept.imp fun _ _ h => h.resKept
    have hinv' : Env.SimInvariant D Δ Γ [] Ω' :=
      hbindings.simInvariant_of_sim_resCoreO hD hinv (fun a ha => by rw [hhid] at ha; exact ha)
        hval' hhidden' hfrozen (by rw [hcur']) horc hres'
        (hbindings.residualKillStepsOn (Finset.range Ω.bindings.length) hinv (by rw [hcur'])
          hrest hder houtcls (RetargetedBindings.forgetContextKillSteps' hD hbindings hinv rfl) rfl)
        hdo
        /- no row `Env.SimKitOpen.subtypeRetarget` (round m227A) -/
        (hp3f := fun _ => by
          simpa only [Env.consAnonList_nil] using
            (show Env.LoansLandedOuter D Γ Ω by
              simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter).layout_m227A
              hcurL hhid hchL hlayL)
        /- the kill-step kit: no row `Env.SimKitOpen.subtypeRetargetKS` (round m223A) -/
        (hksf := fun _ => hbindings.simKitKS_of_layout_m221I hinv (by rw [hcur'])
          fun _ _ _ _ hq hq' => (hkeptAt hq hq').layout)
        (hplf := fun _ => by
          simpa only [Env.consAnonList_nil] using
            (show Env.PromiseLandedOuter D Γ Ω by
              simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter).layout_m227A
              hcurL hhid hchL hlayL)
        (hfvf := fun _ => by
          simpa only [Env.consAnonList_nil] using
            hbindings.fksViewHidUnprot_of_layout hinv
              (fun _ _ _ _ hq hq' => (hkeptAt hq hq').layout) rfl)
        /- round m258B: `outer_unexposed` across the layout restore (no temporary row) -/
        (houf := fun _ => by
          rw [Env.consAnonList_nil]
          have hou₀ := hinv.outerUnexposed
          rw [Env.consAnonList_nil] at hou₀
          exact hou₀.layout_m258B hcurL
            (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl
              (fun p => by rw [RetargetedBindings.anchors_eq hbindings])) hlayL)
        /- round m354A: `outer_nf_syn` across the layout restore -/
        (hnff := fun _ => by
          simpa only [Env.consAnonList_nil] using
            hinv.outerNFSyn_nil_m354A.layout_m354A (D := D) hcurL hchL
              (fun p => by rw [RetargetedBindings.anchors_eq hbindings]) hlayL)
        /- round m367B: `outer_mb_syn` across the layout restore -/
        (hmbf := fun _ => by
          simpa only [Env.consAnonList_nil] using
            hinv.outerMbSyn_nil_m367B.layout_m367B (D := D) hcurL hchL
              (fun p => by rw [RetargetedBindings.anchors_eq hbindings]) hlayL)
        (hrb₀ := hinv.rbNil_m418B)
        (hpin2V := by
          have hp2V₀ : Env.CurHiddenPinned2V Γ Ω := by
            simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
          have hprot : Env.prot Γ Ω = Env.prot Γ Ω' :=
            Env.prot_congr rfl hhid.symm (RetargetedBindings.anchors_eq hbindings).symm
          have hpb_erase : ∀ {H : Lifetime → Prop} {u : Value},
              u.eraseTypes.PinBlocks H ↔ u.PinBlocks H := by
            intro H u
            cases u with
            | bot o _ => cases o with | none | some => rfl
            | deadMutBorrow _ _ _ _ _ o => cases o with | none | some => rfl
            | deadShrBorrow _ _ _ o => cases o with | none | some => rfl
            | adt _ _ cons => cases cons with | false | true => rfl
            | resLoan res => cases res with | false | true => rfl
            | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
            | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
            | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
            | fnPtr | ifThenElse | variants => rfl
          have herase_pb : ∀ {H : Lifetime → Prop} {u₁ u₂ : Value},
              u₁.EraseRel u₂ → u₁.PinBlocks H → u₂.PinBlocks H := by
            intro H u₁ u₂ hr hb
            rcases hr with rfl | he
            · exact hb
            · exact hpb_erase.mp (he ▸ hpb_erase.mpr hb)
          refine hp2V₀.transport ?_ (fun a ha => by rwa [hhid] at ha) hprot.subset
          rintro ⟨pos, P⟩ ℓ α₀ a τ_p_0 τ_p w' hr hnotcur ⟨x, root', hb', hpin'⟩ -
          obtain ⟨root, hb, her, -⟩ := hlayL pos (.named x) root' hb'
          have hrd' : Read root' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
            cases hr with
            | base hl hrd =>
                have hlk : Ω'.lookup pos = some root' := by simp [Env.lookup, hb']
                rw [Option.some.inj (hl.symm.trans hlk)] at hrd
                exact hrd
          obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes (.inr her.symm) hrd'
          obtain ⟨τ₀₁, τ₁, w₁, rfl⟩ : ∃ τ₀₁ τ₁ w₁, u = .mutBorrow ℓ α₀ (some a) τ₀₁ τ₁ w₁ := by
            rcases huu with rfl | he
            · exact ⟨τ_p_0, τ_p, w', rfl⟩
            · simp only [Value.eraseTypes] at he
              obtain ⟨τ₀₁, τ₁, w₁, rfl, -⟩ := Value.eraseTypes_eq_mutBorrow_m227A he
              exact ⟨τ₀₁, τ₁, w₁, rfl⟩
          refine ⟨⟨pos, P⟩, ℓ, α₀, τ₀₁, τ₁, w₁, .base (by simp [Env.lookup, hb]) hu, ?_,
            x, root, hb, fun P₁ e P₂ u₀ hP hu₀ hblk => ?_⟩
          · intro hout
            apply hnotcur
            unfold Env.OutsideCurFrame at hout ⊢
            omega
          · obtain ⟨u', hu', huu'⟩ := Value.read_of_eraseTypes (.inr her) hu₀
            have hblk' : u'.PinBlocks (fun η => η = a ∨ η ∈ Ω'.chain a) := by
              rw [hchL]
              exact herase_pb huu'.symm hblk
            exact hpin' P₁ e P₂ u' hP hu' hblk') hup' rfl
    refine ⟨Ω', Reorg.single (DirectReorg.subtype rfl (hbindings.envSubtype hframes)
        hinv'.core.wellFormedAndLive.allLive
        (Env.VariantsValid.of_hidden hinv'.core.wellFormedAndLive.allLive hinv'.hiddenWf.2.2.1)),
      hcur', hinv', ?_, ?_, hhid,
      RetargetedBindings.anchors_eq hbindings, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hout']
      exact ⟨hfS, ρ, hρ, hbS⟩
    · rw [hout']
      exact hto'
    · rw [hout']
      exact curFrame_length_of_elemRel h₂
    · rw [hout']
      exact haf
    · intro x r' hmem
      rw [hout'] at hmem
      obtain ⟨q, hq, hk⟩ := forall₂_exists_left hbE hmem
      have hb : q = (BC.Binder.named x, q.2) := Prod.ext hk.1.symm rfl
      exact ⟨q.2, r', hb ▸ hq, hk.2.2.2.2.2.2.2.2.1, .inl rfl⟩
    · intro Γ₀ hvars b hb P name w hr
      obtain ⟨q, hq, hk⟩ := forall₂_exists_left hkept hb
      obtain ⟨P', hr'⟩ := hk.2.2.2.2.2.2.2.1 hr
      exact hvars q hq hr'

end BorrowCheck.LLBCA.Call

end
