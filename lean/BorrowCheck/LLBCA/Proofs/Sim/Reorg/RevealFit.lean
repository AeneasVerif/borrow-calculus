module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Unfold
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubtypeInside
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealInit
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePhysical
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports

/-!
# The fit step of policy P before a reveal

Before a reveal (Reorg-Unfold, Eval-Match-Adt), the fields of the folded value are fitted to the
declared field types by a Reorg-Subtype inside the folded value
(`Env.SimInvariant.subtypeInsideFolded`). Once the fields' BC views are the declared field types,
their lifetimes are those of the lifetime and type arguments, which `Γ` sees, and the
existentials `η⃗` of the value: no lifetime hidden by another folded value remains in a field's
BC view (the first hypothesis of `unfold_plain_sim_fit`). The premise this step takes from the
retargeting is `Env.FrozenKillStepsBelow` of the fitted environment
(`reports/bc3-r10w2-unfold.md`, Round 13). It comes from G-1 on the one re-derived binding
(`Env.FrozenKillStepsV1.of_updateFit`), whose folded-fields premise is weakened to the dead
borrows inside folded values hiding their initial lifetime (`Value.DeadHidingKillSteps`). The
preparation of a reveal (`reveal_fit_prepare`) combines the fit with `reveal_initLfts`; it is
fused with the unfold (`reports/bc3-hcs-design-v17.md`, Revision 25): it ends in
`Env.SimInvariantFit`, `sim_inv` without FKS at the borrows the fit itself may kill
(`Env.FitExempt`), and `unfold_plain_sim_fit` restores the full `sim_inv`. The fit itself is
`reveal_fit_construct`: the fitted fields (`Value.fitFoldedAdt`), the in-folded Reorg-Subtype
ending in the fit invariant (`Env.SimInvariant.subtypeAtFit`), whose FKS is G-1 outside
`Env.FitExempt` (`Env.FrozenKillStepsV1.of_updateFitExempt`, `Value.fitWrite_deadHiding`), and
the transport of the place across the write (`PlaceEval.write_end`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Declared field views mention no foreign hidden lifetime.** Fields whose BC views are the
    declared field types of a folded value with lifetime arguments live in `Γ`, type arguments
    valid in `Γ` and existentials `η⃗` mention, among the lifetimes unknown to `Γ`, only `η⃗`. -/
theorem fields_hidden_of_declared {Γ : BC.LftCtx} {X : List Lifetime}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    (hαs : ∀ α ∈ αs, BC.LftValid Γ α) (hτs : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (hX : ∀ a ∈ X, a ∉ Γ.lifetimes)
    (hfit : ∀ υ ∈ υs, υ.toBC ∈ T_d.fieldTypesExists n αs τs (ηs.map some)) :
    ∀ υ ∈ υs, ∀ a ∈ υ.toBC.lifetimes, a ∈ X → a ∈ ηs := by
  intro υ hυ a ha haX
  have hlive : ∀ b, BC.LftLive Γ b → BC.LftLive (Γ.extend ηs []) b :=
    fun b hb => (BC.LftCtx.extend_nil_live Γ ηs b).mpr (.inl hb)
  have hval : υ.toBC.ValidLifetimes (Γ.extend ηs []) :=
    BC.TypeDecl.fieldTypesExists_allLive
      (fun α hα => by
        cases α with
        | none => exact Or.inl rfl
        | some b => exact BC.LftValid_some.mpr (hlive b (BC.LftValid_some.mp (hαs _ hα))))
      (BC.Tys.allValid_iff.mpr fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (hτs τ hτ))
      n
      (fun γ hγ => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hγ
        exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live Γ ηs g).mpr (.inr hg)))
      (hfit υ hυ)
  rcases (BC.LftCtx.extend_nil_live Γ ηs a).mp
      (BC.Ty.ValidLifetimes.live_of_mem _ hval ha) with h | h
  · exact absurd (BC.LftCtx.live_sub_lifetimes Γ a h) (hX a haX)
  · exact h

/-- **The dead kill-steps inside a folded value hiding the initial lifetime** of a re-derived
    binding `v'` of source `v`: every mutable borrow of `v'` with `α = ∅` inside a folded value
    hiding its initial lifetime `α₀` or a lifetime of `α₀`'s chain, with `α₀` hidden and
    unprotected, is kept from `v` (same signature, same BC view of the content, folded ancestors
    hiding a lifetime transported), or satisfies its kill-step
    (`Value.FoldFieldsKept.deadHidingKillSteps`; `RetargetedBindings.residualKillStepsOn` no
    longer needs it, such a borrow being exempt there). Such a borrow is not a pin target (it is not
    `PinnableAlong` for `α₀`'s chain), so L7.2 says nothing about it; the kill-step is the PIN
    premise of `Reorg-PinDeadMutableBorrow`. -/
def Value.DeadHidingKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω' : Env)
    (v v' : Value) : Prop :=
  ∀ (P' : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v' P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → v'.InsideFoldedHidingAlong P' a →
    (a = α₀ ∨ a ∈ Ω'.chain α₀) → α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' →
    (∃ (P : PathElems) (w : Value), Read v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
        w.toBC = w'.toBC ∧ ∀ c, v.InsideFoldedHidingAlong P c → v'.InsideFoldedHidingAlong P' c) ∨
      HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p

/-- `Value.DeadHidingKillSteps` outside the exempt positions `X` (`Env.FitExempt` for the fit
    before a reveal: the borrows the fit itself may kill). -/
def Value.DeadHidingKillStepsExcept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω' : Env)
    (X : PathElems → Lifetime → Prop) (v v' : Value) : Prop :=
  ∀ (P' : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v' P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → ¬ X P' α₀ →
    v'.InsideFoldedHidingAlong P' a →
    (a = α₀ ∨ a ∈ Ω'.chain α₀) → α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' →
    (∃ (P : PathElems) (w : Value), Read v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
        w.toBC = w'.toBC ∧ ∀ c, v.InsideFoldedHidingAlong P c → v'.InsideFoldedHidingAlong P' c) ∨
      HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p

theorem Value.DeadHidingKillSteps.except {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω' : Env}
    {v v' : Value} (h : Value.DeadHidingKillSteps D Δ Γ Ω' v v')
    (X : PathElems → Lifetime → Prop) : Value.DeadHidingKillStepsExcept D Δ Γ Ω' X v v' :=
  fun P' ℓ α₀ a τ_p_0 τ_p w' hr _ hh ha hs => h P' ℓ α₀ a τ_p_0 τ_p w' hr hh ha hs

/-- A binding keeping its folded fields keeps its dead borrows inside folded values hiding a
    lifetime. -/
theorem Value.FoldFieldsKept.deadHidingKillSteps {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω' : Env}
    {v v' : Value} (hff : v.FoldFieldsKept v') : Value.DeadHidingKillSteps D Δ Γ Ω' v v' :=
  fun _ _ _ _ _ _ _ hr hh _ _ => .inl (hff.origin hh hr)

/-- **`RetargetedBindings.residualKillStepsOn` with the folded-fields premise weakened** to the
    one place it is used: `hder`'s `Value.FoldFieldsKept` is replaced by
    `Value.DeadHidingKillSteps` (`horig`), which a re-derivation that rewrites the fields of a
    folded value hiding a lifetime (the fit before a reveal) can still provide. The proof is
    `residualKillStepsOn`'s, except in the fourth case of `Subtype.mbOrigin`. -/
theorem RetargetedBindings.residualKillStepsOnOrigin {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (S : Finset Nat)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (hderRes : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      q.2.ResKept q'.2)
    (E : Path → Lifetime → Prop)
    (horig : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      Value.DeadHidingKillStepsExcept D Δ Γ Ω' (fun P' a => E ⟨i, P'⟩ a) q.2 q'.2)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S)
    (hfc : RetargetedBindings.ForgetContextKillSteps D Δ Γ Ω Ω')
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      (¬ E π' α₀ → (α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
          (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
        (¬ Ω'.InsideFoldedHidingChain π' α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
      (∀ a, α = some a → Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
        a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p) := by
  intro π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hkres
  have hres : BindingsResKept Ω.bindings Ω'.bindings := by
    refine List.forall₂_iff_get.mpr ⟨hbindings.forall₂.length_eq, fun i h₁ h₂ => ?_⟩
    have hs : Ω.bindings[i]? = some (Ω.bindings.get ⟨i, h₁⟩) := by simp
    have ht : Ω'.bindings[i]? = some (Ω'.bindings.get ⟨i, h₂⟩) := by simp
    by_cases hi : i ∈ S
    · exact hderRes i hi _ _ hs ht
    · rw [hrest i hi, hs, Option.some.injEq] at ht
      rw [← ht]
      exact fun _ h => h
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfks : Env.FrozenKillStepsV1 D Δ Γ Ω := hconsΩ₀ ▸ hinv.frozenKillSteps.1
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hu]
    exact BC.Ctx.Le.refl _
  obtain ⟨hhid, -, -⟩ := hbindings.hiddenWf_selfref (hconsΩ₀ ▸ hinv.hiddenWf)
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
      Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, v', htgt, hrd⟩
  obtain ⟨⟨b₀, v⟩, hsrc, hb, -, hsub, -, hwf', -⟩ :=
    List.Forall₂.exists_of_getElem?_right hbindings.forall₂ htgt
  simp only at hb
  subst hb
  have hfromKept : Env.KeptFrom Ω Ω' ⟨pos, P'⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
          (Ω'.OutsideCurFrame ⟨pos, P'⟩ ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
        (¬ Ω'.InsideFoldedHidingChain ⟨pos, P'⟩ α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) :=
    fun hk hprem hex => hfks.of_keptFrom hhid hbindings.anchors_eq hle hcur hprem hex hk
  by_cases hS : pos ∉ S
  · -- outside `S`: the binding is unchanged
    have hvv : v' = v := by
      have h := hrest pos hS
      rw [htgt, hsrc, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2
    subst hvv
    have hinvis : b₀ = .anon ∨ ¬ v'.VisibleAlong P' := by
      cases b₀ with
      | anon => exact .inl rfl
      | named x => exact .inr fun hvv => hnv ⟨x, v', htgt, hvv⟩
    have hk : Env.KeptFrom Ω Ω' ⟨pos, P'⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ :=
      ⟨b₀, v', v', hsrc, htgt, P', w', hrd, hinvis, rfl, fun _ h => h, fun hn => by
        obtain ⟨x, u, hu, hnu⟩ := Env.insideFoldedNotHiding_iff_along.mp hn
        change Ω'.bindings[pos]? = _ at hu
        rw [htgt] at hu
        cases hu
        exact .inr hnu⟩
    refine ⟨fun _ => hfromKept hk, fun a ha hout hα₀ ha_nh hfr => ?_⟩
    subst ha
    have hpos : Ω.curFrame.bindings.length ≤ pos := by
      unfold Env.OutsideCurFrame at hout
      rw [hcur] at hout
      exact hout
    have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
      have h := hinv.frozenKillSteps2.real
      simpa only [Env.consAnonList_nil] using h.1
    have hnvis : ¬ Ω.VisiblePath ⟨pos, P'⟩ := by
      rintro ⟨x, u, hu, hvu⟩
      change Ω.bindings[pos]? = _ at hu
      rw [hsrc] at hu
      cases hu
      rcases hinvis with hn | hn
      · cases hn
      · exact hn hvu
    have hk₀ := hv2.2 ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w'
      ⟨.base (by simp [Env.lookup, hsrc]) hrd, hnvis, hpos,
        by rwa [← hbindings.hidden_eq], by rwa [← hbindings.hidden_eq], hfr⟩
    rw [hbindings.hctx_eq hu]
    exact hk₀
  -- in `S`: the outer class is `houtcls`, the current class is re-derived
  rw [not_not] at hS
  have hff := horig pos hS _ _ hsrc htgt
  refine ⟨fun hE hprem hex => ?_, fun a ha hout hα₀ ha_nh hfr =>
    (houtcls ⟨pos, P'⟩ ℓ α₀ α τ_p_0 τ_p w' hS hout hr hnv hα₀ hkres).2 a ha ha_nh hfr⟩
  rcases hprem with hsubj | ⟨hout, hfr⟩
  swap
  · exact (houtcls ⟨pos, P'⟩ ℓ α₀ α τ_p_0 τ_p w' hS hout hr hnv
      (fun h => hfr (Finset.mem_union_right _ h)) hkres).1
      (fun h => hfr (Finset.mem_union_left _ h)) hex
  have hp2 : Ω'.HiddenPinned2 Γ := hbindings.hiddenPinned2_res hinv hres
  have hp2₀ : Ω.HiddenPinned2 Γ := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2.real
  have hcons' : ∀ b v, (b, v) ∈ Ω'.bindings → v.ConsHidesNothing := fun b v hm => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨_, _, hret⟩ := List.Forall₂.exists_of_getElem?_right hbindings.forall₂ hi
    exact hret.2.2.2.2.1.consHidesNothing hD
  have hnoIFNH : α ≠ none → ¬ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ := fun hα hin =>
    absurd hsubj (hp2.not_subject hr (hin.pinnable_of_not_exempt hcons' hex))
  have hα₀ : α₀ ∈ Ω.hidden := by
    rw [← hbindings.hidden_eq]
    exact List.mem_toFinset.mp (Finset.mem_sdiff.mp hsubj).1
  have hPeq : Env.prot Γ Ω = Env.prot Γ Ω' :=
    Env.prot_congr_perm rfl fun p => by rw [hbindings.anchors_eq]
  have hsrcPin : ∀ (x : String) (P : PathElems) (α₁ : Option Lifetime) (τ₁ : BC.Ty)
      (w : Value), Ω.bindings[pos]? = some (.named x, v) →
      Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w) →
      v.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P → False := fun x P α₁ τ₁ w hx hrP hpP =>
    (Finset.mem_sdiff.mp hsubj).2 (hPeq ▸ hp2₀ ⟨pos, P⟩ ℓ α₀ α₁ τ_p_0 τ₁ w
      (.base (by simp [Env.lookup, hx]) hrP) ⟨x, v, hx, hpP⟩ hα₀)
  have hkeptAt : ∀ (P : PathElems) (w : Value), Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.toBC = w'.toBC → (∀ a, v.InsideFoldedHidingAlong P a → v'.InsideFoldedHidingAlong P' a) →
      (α = none ∨ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) := by
    intro P w hrP hwP hH
    by_cases hvis : b₀ = .anon ∨ ¬ v.VisibleAlong P
    · refine hfromKept ⟨b₀, v, v', hsrc, htgt, P, w, hrP, hvis, hwP, hH, fun hin => ?_⟩
        (.inl hsubj) hex
      by_cases hα : α = none
      · exact .inl hα
      · exact absurd hin (hnoIFNH hα)
    · simp only [not_or, not_not] at hvis
      obtain ⟨hnamed, hva⟩ := hvis
      cases b₀ with
      | anon => exact absurd rfl hnamed
      | named x =>
          exact (hsrcPin x P α τ_p w hsrc hrP (hva.pinnableAlong
            (UnfoldedClean.of_wellFormed hD (hwal.mono_allowDead.bindingsWf _
              (List.mem_of_getElem? hsrc))))).elim
  have hforget : (b₀ = .anon ∨ v'.ForgetBlockedAlong P' ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
        P' = Q ++ e :: R ∧ Read v' Q u ∧ u.resLoanFlag = some (r, false)) →
      (α = none ∨ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) := by
    intro hctx
    have hsk := hfc pos b₀ v' htgt P' ℓ α₀ α τ_p_0 τ_p w' hrd (.inl hsubj) hctx
    obtain ⟨Α', hwm⟩ := hwf'.read hrd hD
    refine ⟨fun hc => ?_, fun _ => HasType.mono (BC.Ctx.Le.kill hle _)
      (hsk.mono (BC.Ctx.Le.kill_le hwm.1))⟩
    by_cases hα : α = none
    · subst hα
      exact HasType.mono hle hsk
    · exact absurd (hc.resolve_left hα) (hnoIFNH hα)
  have hvl : v.VmlLive (Env.hctx Γ Ω) :=
    VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsrc))
  have hc : Ω.chain α₀ = Ω'.chain α₀ :=
    Env.chain_congr hbindings.hidden_eq.symm hbindings.anchors_eq.symm α₀
  rcases hsub.mbOrigin (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) hvl P'
      ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ w' hrd rfl with
    ⟨P, w, hrP, hwP, hH, -, -⟩ | ⟨P, α₁, τ₁, w, hrP, hpP, hrl⟩ | hfb | ⟨a, ha, hh⟩
  · exact hkeptAt P w hrP hwP hH
  · cases b₀ with
    | anon => exact hforget (.inl rfl)
    | named x =>
        by_cases hRL : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value)
            (r : LoanId), P = P₁ ++ e :: P₂ ∧ Read v P₁ u ∧ u.resLoanFlag = some (r, false)
        · obtain ⟨P₁, e, P₂, u, r, hP, hu, hf⟩ := hRL
          have hid : u.resLoanId = some r := by
            cases u with
            | resLoan res =>
                simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
                simp [Value.resLoanId, hf.1]
            | _ => simp [Value.resLoanFlag] at hf
          obtain ⟨Q₁, e', Q₂, u', hQ, hu', hr'⟩ := hrl r ⟨P₁, e, P₂, u, hP, hu, hid⟩
          obtain ⟨res', hf'⟩ := Value.resLoanFlag_of_resLoanId hr'
          cases res' with
          | false => exact hforget (.inr (.inr ⟨Q₁, e', Q₂, u', r, hQ, hu', hf'⟩))
          | true =>
              exact (hbindings.keep_of_resKept hinv hres pos _ v v' hsrc htgt r P₁ Q₁ u u'
                hu hf hu' hf').elim
        · refine (hsrcPin x P α₁ τ₁ w hsrc hrP fun P₁ e P₂ u hP hu hblk => ?_).elim
          rw [hc] at hblk
          by_cases hid : u.resLoanId = none
          · exact hpP P₁ e P₂ u hP hu ⟨hblk, hid⟩
          · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
            exact hRL ⟨P₁, e, P₂, u, r, hP, hu, Value.resLoanFlag_of_pinBlocks hr hblk⟩
  · exact hforget (.inr (.inl hfb))
  · by_cases hα : α = none
    · subst hα
      rcases hff P' ℓ α₀ a τ_p_0 τ_p w' hrd hE hh ha hsubj with ⟨P, w, hrP, hwP, hHP⟩ | hk
      · exact hkeptAt P w hrP hwP hHP
      · exact ⟨fun _ => hk, fun h => absurd rfl h⟩
    · refine absurd (Env.InsideFoldedHidingChain.iff_exists.mpr ?_) hex
      rcases ha with rfl | hη
      · exact .inl (Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh⟩)
      · exact .inr ⟨a, hη, Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh⟩⟩

/-- **`frozen_kill_steps` after re-deriving one current-frame binding**, from G-1
    (`RetargetedBindings.residualKillStepsOnOrigin` on `{i}`, with the shared G-7 discharge
    `RetargetedBindings.forgetContextKillSteps'`): the outer class is vacuous in the current
    frame, the other bindings are unchanged. The re-derived binding must keep its dead borrows
    inside folded values hiding their initial lifetime, or give their kill-step (`hdh`). -/
theorem Env.FrozenKillStepsV1.of_updateFit (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {b : BC.Binder} {old out : Value}
    (hget : Ω.bindings[i]? = some (b, old)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hdh : Value.DeadHidingKillSteps D Δ Γ (Ω.update i out) old out) (hres : old.ResKept out) :
    Env.FrozenKillStepsV1 D Δ Γ (Ω.update i out) := by
  have hcur := Env.curFrame_bindings_length_update Ω i out
  have hbind := Env.bindings_update Ω i out hget
  have hrest : ∀ j ∉ ({i} : Finset Nat), (Ω.update i out).bindings[j]? = Ω.bindings[j]? :=
    fun j hj => by
      rw [hbind]
      exact List.getElem?_set_ne fun h => hj (Finset.mem_singleton.mpr h.symm)
  have hder : ∀ j ∈ ({i} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
      (Ω.update i out).bindings[j]? = some q' → q.2 = old ∧ q'.2 = out := by
    intro j hj q q' hq hq'
    obtain rfl := Finset.mem_singleton.mp hj
    rw [hget, Option.some.injEq] at hq
    have hlt : j < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
    rw [hbind, List.getElem?_set_self hlt, Option.some.injEq] at hq'
    subst hq hq'
    exact ⟨rfl, rfl⟩
  have hrk := hb.residualKillStepsOnOrigin {i} hinv hcur hrest
    (fun j hj q q' hq hq' => by
      obtain ⟨h₁, h₂⟩ := hder j hj q q' hq hq'
      rw [h₁, h₂]
      exact hres)
    (fun _ _ => False)
    (fun j hj q q' hq hq' => by
      obtain ⟨h₁, h₂⟩ := hder j hj q q' hq hq'
      rw [h₁, h₂]
      exact hdh.except _)
    (.of_curFrame hcur fun j hj => (Finset.mem_singleton.mp hj) ▸ hi)
    (RetargetedBindings.forgetContextKillSteps' hD hb hinv)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  exact hb.frozenKillSteps_of_residual hD
    (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
    hinv.core.anonDroppable hinv.frozenKillSteps.1 (fun a ha => by rwa [hb.hidden_eq] at ha) hcur
    fun π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hprem hex hk =>
      (hrk π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hk).1 id hprem hex

/-- `RetargetedBindings.frozenKillSteps_of_residual` outside the fit-exempt positions
    (`Env.FitExempt`): the residual kill-steps are needed, and `frozen_kill_steps` is
    concluded, only at the positions the fit before a reveal does not exempt. -/
theorem RetargetedBindings.frozenKillStepsFit_of_residual {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (π : Path) (γs : List Lifetime)
    (hres : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), ¬ Ω'.FitExempt π γs π' α₀ →
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      (α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
        (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
      (¬ Ω'.InsideFoldedHidingChain π' α₀) →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p))
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.FrozenKillStepsV1Fit D Δ Γ Ω' π γs := by
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hu]
    exact BC.Ctx.Le.refl _
  rintro π' ℓ α₀ α τ_p_0 τ_p w' hE ⟨hr, hvis, hprem, hex⟩
  rcases hbindings.keptFrom_or_residual hD hcl hdrop hr hvis with hk | hk | hk | hk
  · exact hfks.of_keptFrom hhid hbindings.anchors_eq hle hcur hprem hex hk
  · exact hk.killSteps hD hle hr
  · exact hk.killSteps hD hle hr
  · exact hres π' ℓ α₀ α τ_p_0 τ_p w' hE hr hvis hprem hex hk

/-- **`frozen_kill_steps` after the fit of one current-frame binding, outside the fit-exempt
    positions**: `Env.FrozenKillStepsV1.of_updateFit` with the dead kill-steps inside folded
    values hiding their initial lifetime needed only outside `Env.FitExempt`
    (`reports/bc3-hcs-design-v17.md` R25.2: the borrows the fit itself may kill are exempt). -/
theorem Env.FrozenKillStepsV1.of_updateFitExempt (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {b : BC.Binder} {old out : Value}
    (hget : Ω.bindings[i]? = some (b, old)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (π : Path) (γs : List Lifetime)
    (hdh : Value.DeadHidingKillStepsExcept D Δ Γ (Ω.update i out)
      (fun P' a => (Ω.update i out).FitExempt π γs ⟨i, P'⟩ a) old out)
    (hres : old.ResKept out) :
    Env.FrozenKillStepsV1Fit D Δ Γ (Ω.update i out) π γs := by
  have hcur := Env.curFrame_bindings_length_update Ω i out
  have hbind := Env.bindings_update Ω i out hget
  have hrest : ∀ j ∉ ({i} : Finset Nat), (Ω.update i out).bindings[j]? = Ω.bindings[j]? :=
    fun j hj => by
      rw [hbind]
      exact List.getElem?_set_ne fun h => hj (Finset.mem_singleton.mpr h.symm)
  have hder : ∀ j ∈ ({i} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
      (Ω.update i out).bindings[j]? = some q' → q.2 = old ∧ q'.2 = out ∧ j = i := by
    intro j hj q q' hq hq'
    obtain rfl := Finset.mem_singleton.mp hj
    rw [hget, Option.some.injEq] at hq
    have hlt : j < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
    rw [hbind, List.getElem?_set_self hlt, Option.some.injEq] at hq'
    subst hq hq'
    exact ⟨rfl, rfl, rfl⟩
  have hrk := hb.residualKillStepsOnOrigin {i} hinv hcur hrest
    (fun j hj q q' hq hq' => by
      obtain ⟨h₁, h₂, -⟩ := hder j hj q q' hq hq'
      rw [h₁, h₂]
      exact hres)
    (fun π_b a => (Ω.update i out).FitExempt π γs π_b a)
    (fun j hj q q' hq hq' => by
      obtain ⟨h₁, h₂, rfl⟩ := hder j hj q q' hq hq'
      rw [h₁, h₂]
      exact hdh)
    (.of_curFrame hcur fun j hj => (Finset.mem_singleton.mp hj) ▸ hi)
    (RetargetedBindings.forgetContextKillSteps' hD hb hinv)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  exact hb.frozenKillStepsFit_of_residual hD
    (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
    hinv.core.anonDroppable hinv.frozenKillSteps.1 (fun a ha => by rwa [hb.hidden_eq] at ha) hcur
    π γs fun π' ℓ α₀ α τ_p_0 τ_p w' hE hr hnv hprem hex hk =>
      (hrk π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hk).1 hE hprem hex

/-- `Env.FrozenKillStepsV1.of_updateFit` for a re-derived binding keeping its folded fields
    (`hff`). The fit of a folded value hiding a lifetime does not keep them (its own fields
    change); it goes through `of_updateFit`. -/
theorem Env.FrozenKillStepsV1.of_updateResOn (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {b : BC.Binder} {old out : Value}
    (hget : Ω.bindings[i]? = some (b, old)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hff : old.FoldFieldsKept out) (hres : old.ResKept out) :
    Env.FrozenKillStepsV1 D Δ Γ (Ω.update i out) :=
  of_updateFit hD hinv hget hi hb hff.deadHidingKillSteps hres

/-- `Env.FrozenKillStepsBelow` is the restriction of `Env.FrozenKillStepsV1`. -/
theorem Env.FrozenKillStepsV1.below {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsV1 D Δ Γ Ω) (π : Path) : Env.FrozenKillStepsBelow D Δ Γ Ω π :=
  fun S => h (π ++ S)

/-- `Env.SimInvariant.subtypeNamed_ofG` ending in `Env.SimInvariantFit`: `frozen_kill_steps` of
    the result is needed only outside the fit-exempt positions (`Env.FitExempt`,
    `reports/bc3-hcs-design-v17.md` R25.2), and is concluded there only. The rewritten binding is
    of the current frame (`hi`; round m197A, in place of the anchor-step premise of an outer
    one, which its only caller discharged by `hi`), so the stored landing clauses are the
    source's. Round m272B: F‴ₕ of the result (`hfv`, from the retargeting, e.g.
    `RetargetedBindings.fksViewHidUnprot_of_sim_m221I`) is stored in the fit state. -/
theorem Env.SimInvariant.subtypeNamedFit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {x : String} {old out : Value}
    (hget : Ω.bindings[i]? = some (.named x, old))
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hto : out.toBC = old.toBC) (hinit : out.initLfts ⊆ old.initLfts)
    (hi : i < Ω.curFrame.bindings.length)
    {π : Path} {γs : List Lifetime}
    (hfks : Env.FrozenKillStepsV1Fit D Δ Γ (Ω.update i out) π γs)
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out))
    (hp2 : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      (Ω.update i out).HiddenPinned2 Γ)
    (hO : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.FksOuter D Δ Γ (Ω.update i out)) (hac : old.ACKept out)
    (hfv : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out))
    (hp2V : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.CurHiddenPinned2V Γ (Ω.update i out)) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariantFit D Δ Γ (Ω.update i out) π γs ∧
      (Ω.update i out).toBC = Ω.toBC ∧ Env.SimKitB D Δ Γ (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hl : Ω.lookup i = some old := by simp [Env.lookup, hget]
  have hbindings := RetargetedBindings.updateNamed hwf hget rfl hsub halOut hwfOut hmutOut
    hsharedOut hac
  have hbind : (Ω.update i out).bindings = Ω.bindings.set i (.named x, out) :=
    Env.bindings_update Ω i out hget
  have hmem {b : BC.Binder} {v : Value} (h : (b, v) ∈ (Ω.update i out).bindings) :
      (b, v) ∈ Ω.bindings ∨ (b = .named x ∧ v = out) := by
    rw [hbind] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · simp only [Prod.mk.injEq] at h
      exact .inr h
  have hmem₀ : (BC.Binder.named x, old) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hhid, hval, hhw'⟩ := hbindings.hiddenWf_selfref hhw
  have hheq : (Ω.update i out).hidden = Ω.hidden := hbindings.hidden_eq
  have hhw'' : Env.HiddenWf Γ (Ω.update i out) := hhw' fun y v' hv a ha => by
    rcases hmem hv with hv | ⟨-, rfl⟩
    · intro hah
      have h : a ∈ Ω.hidden.toFinset ∩ v'.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 y v' hv] at h
      simp at h
    · intro hah
      rw [hto] at ha
      have h : a ∈ Ω.hidden.toFinset ∩ old.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 x old hmem₀] at h
      simp at h
  have hfrozen : Env.OuterFrozen Γ (Ω.update i out) :=
    ((hinv.core.outerFrozen.stored : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω).update hl
      (fun h a ha => by
        rcases Finset.mem_union.mp ha with ha | ha
        · rw [hto] at ha
          exact h (Finset.mem_union_left _ ha)
        · exact h (Finset.mem_union_right _ (hinit ha)))).toOuterFrozen
      (Env.hctx_frozen_mono_of_anchors subset_rfl
        (Ω' := Ω.update i out) (fun p hp => by rw [hbindings.anchors_eq]; exact hp))
  obtain ⟨hcore, hcc, hacyc, hhw3⟩ :=
    hbindings.coreFacts_of_shrink hD hwf.mono_allowDead hinv.core.anonDroppable
      hinv.closedCycles hinv.borrowDepAcyclic hval hhw'' hfrozen
      (hbindings.outerAnchOut_m166A (Env.RetargetOut_m166A.update hl
        (by rw [hto]; exact Finset.union_subset_union subset_rfl hinit)
        (fun h => absurd hi (Nat.not_lt.mpr h))) hfrozen
        hinv.core.outerAnch)
  have hpl := hbindings.pinnedLinks hD hwf hinv.pinnedLinks
  have hhp : (Ω.update i out).HiddenPinned Γ := by
    refine (hinv.hiddenPinned : Ω.HiddenPinned Γ).transportW (fun a => by rw [hheq]; rfl)
      (fun p hp => by rw [hbindings.anchors_eq]; exact hp)
      (fun y v hv => ?_)
    rcases hmem hv with hv | ⟨hy, rfl⟩
    · exact ⟨v, hv, subset_rfl⟩
    · injection hy with hy
      subst hy
      exact ⟨old, hmem₀, hinit⟩
  have hwal' : Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hcore.wellFormedAndLive
  have hR := (hp2 hbindings).revealLive (D := D) (Δ := Δ) hwal'.consHidesNothing
  /- the stored landing clauses: the rewritten binding is of the current frame (`hi`), the outer
     bindings are unchanged (no row `Env.SimKitOpen.subtypeRetarget`, round m197A) -/
  have hkits := hinv.outerSame_m197A (Env.curFrame_bindings_length_update Ω i out)
    (fun j hj => by
      rw [Env.bindings_update Ω i out hget]
      exact List.getElem?_set_ne fun h => by omega)
    (fun a => by rw [hheq]) (fun p => by rw [hbindings.anchors_eq])
  have hfks2 : Env.FrozenKillStepsV2Fit D Δ Γ (Ω.update i out) π γs := by
    rintro π_b ℓ α₀ α τ_p_0 τ_p w hE ⟨hr, hnv, hc, hx⟩
    obtain ⟨h₁, h₂⟩ := hfks π_b ℓ α₀ α τ_p_0 τ_p w hE ⟨hr, hnv, hc, hx⟩
    refine ⟨fun hl => ?_, h₂⟩
    rcases hl with hl | hl | ⟨hh, hrv⟩
    · exact h₁ (.inl hl)
    · exact h₁ (.inr hl)
    · by_cases hα : α = none
      · exact h₁ (.inl hα)
      rcases hc with hc | ⟨-, hf⟩
      · exact hR π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hc hx hrv
      · exact absurd (Finset.mem_union_right _ hh) hf
  have hup' : Env.UpWf Γ (Ω.update i out) :=
    Env.UpWf.of_congr (by simpa only [Env.consAnonList_nil] using hinv.upWf)
      (by rw [Env.upConstraints_update])
      (fun c hc => by
        rw [Env.upConstraints_update] at hc
        rw [hheq]
        exact List.mem_toFinset.mp (hinv.upWf.1 c hc).1)
      (fun c hc => by
        rw [Env.upConstraints_update] at hc
        exact (hinv.upWf.1 c hc).2)
      (fun _ _ _ h => h)
      (fun y v' hv β hβ => by
        rcases hmem hv with hv | ⟨hy, rfl⟩
        · exact ⟨y, v', hv, hβ⟩
        · cases hy
          exact ⟨x, old, hmem₀, hto ▸ hβ⟩)
      (fun β hβ c hc hr => by
        rw [Env.upConstraints_update] at hc
        exact hinv.upWf.2.2 β hβ c hc
          (Env.reach_mono_of_anchors subset_rfl (fun p hp => by rwa [hbindings.anchors_eq] at hp) hr))
  refine ⟨Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_update Ω i out).symm) hval
      (Env.VariantsValid.of_hidden hval hhw''.2.2.1)),
    ⟨⟨hcore, hcc, hacyc, hhw3, hhp.pending, hpl, horc,
      Env.AnchorsContained.update hinv.anchorsContained hl (fun a => by rw [hheq])
        (fun p hp => by rw [hsub.anchorList_eq]; exact hp)
        (hac (hhw.2.2.2 _ _ hmem₀).anchorsDead).2,
      hinv.varFrozen.update hl fun w hw => (Call.subtype_varPayloads hsub) ▸ hw,
      hinv.anchorsAcyclic.of_anchors_eq hbindings.anchors_eq, hup'⟩,
      hhp, Env.HiddenPinned2W.ofReal (hp2 hbindings), hfks, hfks2, hO hbindings,
      ⟨by simpa only [Env.consAnonList_nil] using hkits.1,
        by simpa only [Env.consAnonList_nil] using hkits.2⟩, hfv hbindings,
      hbindings.rbHiddenEq_m418B hinv.rbNil_m418B, hup', hp2V hbindings⟩,
    Env.toBC_update_of_toBC hl hto,
    Env.SimKitB.updateNamed hinv hbindings⟩

/-- **A pin path enters no node at which the forgettability transfer of a write is read**
    (`Value.KeptStop`: a reserved loan no longer reserved, a virtual bottom, a dead borrow;
    `Value.pinChildAt` enters none of them). So the reveal fit needs no `Value.ForgetKept`
    (`WriteRead.subtype_write_guarded`). -/
theorem Value.PinAlong.keptFreeAlong : ∀ {v : Value} {P : PathElems}, v.PinAlong P →
    v.KeptFreeAlong P
  | _, [], _ => trivial
  | v, e :: P, h => by
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp h
      have hch := Value.pinChildAt_childAt hc
      refine ⟨fun hs => ?_, fun c' hc' => ?_⟩
      · unfold Value.KeptStop at hs
        split at hs
        next => simp [Value.pinChildAt] at hc
        next => simp [Value.pinChildAt] at hc
        next => simp [Value.pinChildAt] at hc
        next => simp [Value.pinChildAt] at hc
        next => exact hs
      · rw [hch] at hc'
        cases hc'
        exact Value.PinAlong.keptFreeAlong hp

/-- `Env.SimInvariant.subtypeAt` ending in `Env.SimInvariantFit`: `frozen_kill_steps` of the
    result is given (from the retargeting) only outside the fit-exempt positions. -/
theorem Env.SimInvariant.subtypeAtFit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root old new out : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hwr : WriteRead root π.projs old) (hpa : root.PinAlong π.projs)
    (hw : Write root π.projs new out)
    (hsub : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) Ω.loanSet old new)
    (hnv : Value.AllValidLifetimes (Env.hctx Γ Ω) new)
    (hto : new.toBC = old.toBC)
    (hnode : old.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) →
      new.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs))
    (hinit : new.initLfts ⊆ root.initLfts)
    {γs : List Lifetime}
    (hfks : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update π.pos out).bindings →
      Env.FrozenKillStepsV1Fit D Δ Γ (Ω.update π.pos out) π γs)
    (hcur : π.pos < Ω.curFrame.bindings.length) (hres : old.ResKept new)
    (hac : old.ACKept new)
    (hfv : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update π.pos out).bindings →
      Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update π.pos out))
    (hp2V : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update π.pos out).bindings →
      Env.CurHiddenPinned2V Γ (Ω.update π.pos out)) :
    Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧ Env.SimInvariantFit D Δ Γ (Ω.update π.pos out) π γs ∧
      (Ω.update π.pos out).toBC = Ω.toBC ∧
      Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out ∧
      Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω ∧ (Ω.update π.pos out).hidden = Ω.hidden ∧
      (∀ q, q ∈ (Ω.update π.pos out).anchors ↔ q ∈ Ω.anchors) ∧
      Env.SimKitB D Δ Γ (Ω.update π.pos out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hmem₀ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrwf : root.WellFormed D Δ (Env.hctx Γ Ω) ∅ := hwf.bindingsWf _ hmem₀
  have hrval : root.AllValidLifetimes (Env.hctx Γ Ω) :=
    Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive _ hmem₀))
  have hrsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out :=
    hwr.subtype_write_guarded hD hnv hw hrwf (Env.loanSet_subset_of_mem_bindings hmem₀) hsub
      (fun h => absurd (hpa.keptFreeAlong) h) (fun _ _ => by rw [hto]; exact .reflOld rfl) hrval
      (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
        ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp (Env.hiddenLive_of_lookup hl Γ η hη)))
  have hread : EnvRead Ω ⟨π.pos, []⟩ root := .base hl (.base rfl rfl)
  obtain ⟨hmb, hsb⟩ := hrsub.linked (hwf.mutBorrowLinked_hctx_of_envRead hread)
    (hwf.sharedBorrowLinked_hctx_of_envRead hread)
  have hrto : out.toBC = root.toBC := hw.toBC_congr hwr.toRead hto
  have hrinit : out.initLfts ⊆ root.initLfts := fun a ha => by
    rcases Finset.mem_union.mp (hw.initLfts_subset_new ha) with h | h
    · exact h
    · exact hinit h
  have hwfOut : out.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    Value.WellFormed.write_pinAlong_at hw hto hnode hrwf hwr.toRead hpa
  have hacOut : root.ACKept out := hw.acKept hwr.toRead hpa.bot_not_mem hac
  have hheq : (Ω.update π.pos out).hidden = Ω.hidden :=
    (RetargetedBindings.updateNamed hwf hget rfl hrsub (hrval.write hw hnv) hwfOut hmb
      hsb hacOut).hidden_eq
  have hW : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    id (Env.hctx_congr (fun a => by rw [hheq])
      (Env.anchors_update_iff hl (fun p => by rw [hrsub.anchorList_eq]))
      (Env.upConstraints_update ..))
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update π.pos out) :=
    (by simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered :
      Env.OuterRevealedCovered D Δ Γ Ω).envWrite_of_lt_hctx (.base hl hw rfl) hcur
      (fun a => by rw [hheq]) hW
  have houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω (Ω.update π.pos out)
      {π.pos} :=
    .of_curFrame (Env.curFrame_bindings_length_update Ω π.pos out)
      fun j hj => (Finset.mem_singleton.mp hj) ▸ hcur
  have hresB : BindingsResKept Ω.bindings (Ω.update π.pos out).bindings := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact BindingsResKept.set hget (hw.resKept_of fun r hr => by
      obtain rfl := Read.det hr hwr.toRead
      exact hres)
  have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hcur' := Env.curFrame_bindings_length_update Ω π.pos out
  have hrest : ∀ j ∉ ({π.pos} : Finset Nat),
      (Ω.update π.pos out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_ne fun h => hj (Finset.mem_singleton.mpr h.symm)
  have hbindings := RetargetedBindings.updateNamed hwf hget rfl hrsub (hrval.write hw hnv) hwfOut
    hmb hsb hacOut
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hinv.subtypeNamedFit hget hrsub (hrval.write hw hnv) hwfOut hmb hsb hrto hrinit
    hcur (hfks hbindings) horc (fun hb => hb.hiddenPinned2_res hinv hresB)
    (fun hb => hb.outerView_of_residual hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
      hinv.core.anonDroppable hv2 hcur'
      (hb.residualOuterKillStepsOn {π.pos} hinv hcur' hrest houtcls)) hacOut
    /- round m272B: F‴ₕ of the fit state (`Env.SimInvariantFit.fksVH`) across the retargeting -/
    hfv hp2V
  exact ⟨h₁, h₂, h₃, hrsub, hW, hheq,
    Env.anchors_update_iff hl (fun p => by rw [hrsub.anchorList_eq]), h₄⟩

/-- **The fit step.** A Reorg-Subtype inside the folded value at a writable pin path, fitting
    its fields to the declared field types, keeps `sim_inv` and the BC view, and leaves no
    lifetime hidden by another folded value in the fields' BC views. The folded value is in the
    current frame (`hcur`: a reveal goes through a mutable place). The premise `hin`
    (`frozen_kill_steps` at and below the folded value after the fit) is the one the retargeting
    of the fields must provide (`Env.FrozenKillStepsV1.of_updateFit`). -/
theorem reveal_fit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root out : Value}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs υs' : List Value} {ηs : List Lifetime} {φ : Bool}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hwr : WriteRead root π.projs (.adt T n false (some (αs, θ₀)) τs υs ηs none φ))
    (hpa : root.PinAlong π.projs)
    (hw : Write root π.projs (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ) out)
    (hsub : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) Ω.loanSet
      (.adt T n false (some (αs, θ₀)) τs υs ηs none φ) (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hkept : (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).ForgetKept D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hnv : Value.AllValidLifetimes (Env.hctx Γ Ω)
      (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hnode : ∀ Α ad,
      (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).WellFormed D Δ (Env.hctx Γ Ω) Α ad →
      (Value.adt T n false (some (αs, θ₀)) τs υs' ηs none φ).WellFormed D Δ (Env.hctx Γ Ω) Α ad)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hαs : ∀ α ∈ αs, BC.LftValid Γ α) (hτs : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (hfit : ∀ υ ∈ υs', υ.toBC ∈ T_d.fieldTypesExists n αs τs (ηs.map some))
    (hres : (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).ResKept
      (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hac : (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).ACKept
      (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hvk : root.ViewKept (Env.hctx Γ Ω) out) :
    Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC ∧
      ∀ υ ∈ υs', ∀ a ∈ υ.toBC.lifetimes, a ∈ (Ω.update π.pos out).hidden → a ∈ ηs := by
  obtain ⟨hr, hinv', hto⟩ :=
    hinv.subtypeInsideFolded hget hwr hpa hw hsub hkept hnv hnode hin hcur hres hac hvk
  have hcons : Env.consAnonList [] (Ω.update π.pos out) = Ω.update π.pos out := by
    simp [Env.consAnonList]
  have hhw : Env.HiddenWf Γ (Ω.update π.pos out) := hcons ▸ hinv'.hiddenWf
  refine ⟨hr, hinv', hto, fields_hidden_of_declared hαs hτs
    (fun a ha hΓ => ?_) hfit⟩
  have hm : a ∈ (Ω.update π.pos out).hidden.toFinset ∩ Γ.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hΓ⟩
  rw [hhw.2.1] at hm
  exact Finset.notMem_empty a hm

/-- **The fitted fields of a folded value** (`Value.retargetFoldedAdt`, folded to folded): each
    field is retargeted (`BC.Subtype.retargetValueKept`) from its declared-type witness to its
    declared field type, keeping the header, the hidden lifetimes and the anchor. -/
theorem Value.fitFoldedAdt {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {γs : List Lifetime} {φ : Bool}
    (hD : D.WellFormed) (hΩ : Env.WellFormedAndLive D Δ Γ₀ Ω)
    (hcl : BC.Ctx.Le (Env.hctx Γ₀ Ω) Γ)
    (hT : D.HasTypeDecl T T_d)
    (hr : EnvRead Ω π (.adt T c false (some (αs, θ₀)) τs vs γs none φ))
    (hwf : Value.WellFormed D Δ Γ Α (.adt T c false (some (αs, θ₀)) τs vs γs none φ))
    (hal : Value.AllValidLifetimes Γ (.adt T c false (some (αs, θ₀)) τs vs γs none φ))
    (hHL : (Value.adt T c false (some (αs, θ₀)) τs vs γs none φ).HiddenLive Γ)
    (hAD : (Value.adt T c false (some (αs, θ₀)) τs vs γs none φ).AnchorsDead Γ) :
    ∃ outs : List Value,
      Subtype D Δ Γ Α Ω.loanSet (.adt T c false (some (αs, θ₀)) τs vs γs none φ)
        (.adt T c false (some (αs, θ₀)) τs outs γs none φ) ∧
      (∀ υ ∈ outs, υ.toBC ∈ T_d.fieldTypesExists c αs τs (γs.map some)) ∧
      Value.FieldsFitExact D T c αs τs γs outs ∧
      Value.AllValidLifetimes Γ (.adt T c false (some (αs, θ₀)) τs outs γs none φ) ∧
      Value.WellFormed D Δ Γ Α (.adt T c false (some (αs, θ₀)) τs outs γs none φ) ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs γs none φ).FoldsKept D Δ Γ Α
        (.adt T c false (some (αs, θ₀)) τs outs γs none φ) ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs γs none φ).ResKept
        (.adt T c false (some (αs, θ₀)) τs outs γs none φ) ∧
      (Value.adt T c false (some (αs, θ₀)) τs vs γs none φ).ACKept
        (.adt T c false (some (αs, θ₀)) τs outs γs none φ) ∧
      outs.length = vs.length ∧
      (∀ k (h₁ : k < vs.length) (h₂ : k < outs.length), vs[k].FoldFieldsKept outs[k]) ∧
      ((Value.adt T c false (some (αs, θ₀)) τs vs γs none φ).FFAR D Δ Γ →
        (Value.adt T c false (some (αs, θ₀)) τs outs γs none φ).FFAR D Δ Γ) ∧
      (∀ k (h₁ : k < vs.length) (h₂ : k < outs.length), vs[k].ViewKept Γ outs[k]) := by
  have hwf₀ := hwf
  obtain ⟨T_d', hT', hshape, hαs, hτs, hclt, -, hfold, hlen, hcompat, htyped, hwfs, hhead⟩ := hwf
  have hdecl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
  subst T_d'
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
    at hlen hcompat htyped
  let targetTypes := T_d.fieldTypesExists c αs τs (γs.map some)
  have hlenT : vs.length = targetTypes.length := hlen
  have hγlive : ∀ η ∈ γs, η ∈ Γ.live := fun η hη => hHL η (by simp [Value.hidden, hη])
  let Good := fun (outs : List Value) (i : Nat)
      (hi : i < vs.length) (hiTarget : i < targetTypes.length)
      (hiOut : i < outs.length) =>
    Subtype D Δ Γ Α
        ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
          (Value.tuple (outs.take i)).loanSet) vs[i] outs[i] ∧
      outs[i].toBC = targetTypes[i] ∧
      Value.AllValidLifetimes Γ outs[i] ∧
      Value.WellFormed D Δ Γ Α outs[i] ∧
      vs[i].FoldsKept D Δ Γ Α outs[i] ∧ vs[i].ResKept outs[i] ∧ vs[i].ACKept outs[i] ∧
      vs[i].FoldFieldsKept outs[i] ∧ (vs[i].FFAR D Δ Γ → outs[i].FFAR D Δ Γ) ∧
      vs[i].ViewKept Γ outs[i]
  have build : ∀ i (hi : i ≤ vs.length),
      ∃ outs : List Value, outs.length = i ∧
        ∀ j (hj : j < i) (hjSource : j < vs.length)
          (hjTarget : j < targetTypes.length) (hjOut : j < outs.length),
          Good outs j hjSource hjTarget hjOut := by
    intro i hi
    induction i with
    | zero => exact ⟨[], rfl, fun _ hj => by omega⟩
    | succ i ih =>
        have hiSource : i < vs.length := by omega
        have hiTarget : i < targetTypes.length := by omega
        obtain ⟨outs, hlenOut, hgood⟩ := ih (by omega)
        have hr_i := hr.append
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hiSource) rfl
            (Read.base rfl rfl))
        have hvalid_i : vs[i].loanSet ⊆
            (Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
              (Value.tuple (outs.take i)).loanSet := by
          intro ℓ hℓ
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (hr_i.loanSet_subset hℓ))))
        have hal_i : BC.Ty.ValidLifetimes Γ targetTypes[i] :=
          BC.TypeDecl.fieldTypesExists_allLive (fun α hα => hal.1 α hα)
            (BC.Tys.allValid_iff.mpr hal.2.1) c
            (fun γ hγ => by
              obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hγ
              exact BC.LftValid_some.mpr (hγlive g hg))
            (List.getElem_mem hiTarget)
        obtain ⟨target, ⟨hsubTarget, htoTarget, halTarget,
            hwfTarget, -, -, -⟩, hkTarget, hrTarget, haTarget, hfTarget, hffTarget, hvkTarget⟩ :=
          BC.Subtype.retargetValueKept (htyped trivial i hiSource hiTarget) (Ω := Ω) rfl
            (Values.AllValidLifetimes.get hal.2.2.2.2 i hiSource)
            (Values.WellFormed.get hwfs i hiSource)
            (hΩ.mutBorrowLinked_of_envRead_le hcl hr_i)
            (hΩ.sharedBorrowLinked_of_envRead_le hcl hr_i) hvalid_i hal_i hD
            (fun η hη => hHL η (by
              simp only [Value.hidden]
              exact List.mem_append_right _ (Values.mem_hidden_of_getElem hiSource hη)))
            (hAD.2.get i hiSource)
        refine ⟨outs ++ [target], by simp [hlenOut], ?_⟩
        intro j hj hjSource hjTarget hjOut
        by_cases hji : j < i
        · have hold := hgood j hji hjSource hjTarget (by omega)
          simpa [Good,
            List.take_append_of_le_length (show j ≤ outs.length by omega),
            List.getElem_append_left (show j < outs.length by omega)] using hold
        · have hjiEq : j = i := by omega
          subst j
          have htakeOut : outs.take i = outs :=
            (List.take_eq_self_iff outs).mpr (by omega)
          simpa [Good, hlenOut, htakeOut,
            List.take_append_of_le_length (show i ≤ outs.length by omega)] using
            (show Subtype D Δ Γ Α
                ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet) vs[i] target ∧
              target.toBC = targetTypes[i] ∧
              Value.AllValidLifetimes Γ target ∧
              Value.WellFormed D Δ Γ Α target ∧
              vs[i].FoldsKept D Δ Γ Α target ∧ vs[i].ResKept target ∧ vs[i].ACKept target ∧
              vs[i].FoldFieldsKept target ∧ (vs[i].FFAR D Δ Γ → target.FFAR D Δ Γ) ∧
              vs[i].ViewKept Γ target from
              ⟨hsubTarget, htoTarget, halTarget, hwfTarget, hkTarget,
                hrTarget, haTarget, hfTarget, hffTarget, hvkTarget⟩)
  obtain ⟨outs, hlenOut, hgood⟩ := build vs.length le_rfl
  have hlenTarget : outs.length = targetTypes.length := by omega
  have hfitOut : ∀ υ ∈ outs, υ.toBC ∈ targetTypes := by
    intro υ hυ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
    exact List.getElem_mem _
  have hfold' := hfold rfl
  have hwf_out : Value.WellFormed D Δ Γ Α (.adt T c false (some (αs, θ₀)) τs outs γs none φ) := by
    refine ⟨T_d, hT, hshape, hαs, hτs, hclt, fun h => absurd h (by simp), fun _ => hfold',
      ?_, ?_, ?_, Values.WellFormed.of_get (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.2.2.1), hhead⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
      exact hlenTarget
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
      intro k hk hk'
      show BC.Compat D outs[k].toBC targetTypes[k]
      rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
      exact BC.Compat.reflOld rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
      intro _ k hk hk'
      show BC.Subtype D Δ.toBC (Γ.killOpt none) Α outs[k].toBC targetTypes[k]
      rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
      exact .reflOld rfl
  refine ⟨outs, .adt rfl rfl (by simp) (by simp) rfl (fun j _ => BC.Compat.reflOld rfl)
      (fun a₁ t₁ a₂ t₂ h₁ h₂ => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp)
      (fun h => absurd rfl h) hlenOut.symm
      (fun k hk => (hgood k hk hk (by omega) (by omega)).1)
      (fun _ => ⟨T_d, αs, θ₀, rfl, fun h => absurd h (by simp), hT, (hαs αs θ₀ rfl).1, hclt,
        hfold'.1, fun τf hτf k hk hk' => ?_⟩),
    hfitOut, fun T_d' hT' k hk hk' => by
      obtain rfl := hT.unique hT'
      exact (hgood k (by omega) (by omega) hk' hk).2.1,
    ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, Values.AllValidLifetimes.of_get
      (fun i hi => (hgood i (by omega) (by omega) (by omega) hi).2.2.1)⟩,
    hwf_out, ?_, ?_, ?_, hlenOut, fun k h₁ h₂ => (hgood k h₁ h₁ (by omega) h₂).2.2.2.2.2.2.2.1,
    fun hF => ⟨fun αs' θ' T_d' _ hhd hT' k hk hk' => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hhd
        obtain ⟨rfl, rfl⟩ := hhd
        obtain rfl := hT.unique hT'
        show BC.Subtype D Δ.toBC (Γ.killOpt none) ∅ outs[k].toBC targetTypes[k]
        rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
        exact .reflOld rfl, Values.FFAR.of_get fun k hk =>
      (hgood k (by omega) (by omega) (by omega) hk).2.2.2.2.2.2.2.2.1 (hF.2.get k (by omega))⟩,
    fun k h₁ h₂ => (hgood k h₁ h₁ (by omega) h₂).2.2.2.2.2.2.2.2.2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₂)
    exact ⟨rfl, .reflOld rfl⟩
  · subst hτf
    have hgk := (hgood k (by omega) (by omega) (by omega) hk).2.1
    simp only [targetTypes, BC.TypeDecl.fieldTypesExists, BC.Constructor.types,
      List.getElem_map] at hgk
    rw [hgk]
    exact .reflOld rfl
  · intro Γe Αe inside hle hl hcov hfo
    have hγe : ∀ η ∈ γs, η ∈ Γe.live := fun η hη => hl η (hγlive η hη)
    refine ⟨Or.inl (.emptyDead rfl), Values.FoldsOk.of_get fun k hk => ?_⟩
    have hk' : k < vs.length := by omega
    exact (hgood k hk' hk' (by omega) hk).2.2.2.2.1
      (BC.Ctx.Le.extend_anchor_of_live hle hγe)
      (fun x hx => BC.LftCtx.live_extend_anchor (hl x hx))
      (BC.LftSet.allowed_extend_anchor hcov (fun η hη _ hn => absurd (hγe η hη) hn))
      (Values.FoldsOk.get hfo.2 k hk')
  · intro r hr
    simp only [Value.resFalseLoans] at hr ⊢
    exact Values.resKept_of_get hlenOut (fun j hj hj' =>
      (hgood j hj hj (by omega) hj').2.2.2.2.2.1) r hr
  · intro Γa hd
    have hk := Values.acKept_of_get hlenOut (fun j hj hj' =>
      (hgood j hj hj (by omega) hj').2.2.2.2.2.2.1) hd.2
    exact ⟨⟨hd.1, hk.1⟩, hk.2⟩

/-- An unfolded path selects no field of a folded value it crosses
    (`Value.UnfoldedPath.not_folded` of `Reorg/ForgetMBValues.lean`). -/
private theorem fit_unfolded_not_folded {T : String} {n : Nat} {a : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {e : PathElem} {S : PathElems} : ∀ {v : Value} {Q : PathElems},
    v.UnfoldedPath (Q ++ e :: S) → Read v Q (.adt T n false a τs vs ηs ζ φ) → False
  | v, [], hu, hr => by
      cases Read.det hr (.base rfl rfl)
      cases hu with
      | nil h => simp at h
      | step hP hc hadt _ =>
          injection hP with he _
          subst he
          cases e with
          | field f => exact absurd (hadt rfl rfl) (by simp)
          | _ => simp [Value.childAt] at hc
  | v, q :: Q, hu, hr => by
      obtain ⟨c, hc, hcQ⟩ := Read.cons_iff.mp hr
      exact fit_unfolded_not_folded (Value.UnfoldedPath.tail (by simpa using hu) hc) hcQ

open InvisibleBorrowsAt in
/-- **The dead kill-steps of the fit, outside the fit-exempt positions.** Writing at an unfolded
    path a folded value with the same header whose fields keep their folded values hiding a
    lifetime (`Value.FoldFieldsKept`) keeps every dead mutable borrow inside a folded value
    hiding its initial lifetime or a lifetime of its chain, except strictly inside the written
    value with the initial lifetime in `γ⃗` or a lifetime of `γ⃗` in its chain
    (`Env.FitExempt`): there the hiding folded value may be the written one itself. -/
theorem Value.fitWrite_deadHiding {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω' : Env} {π : Path}
    {root out : Value} {T : String} {c : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs outs : List Value} {γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : Read root π.projs (.adt T c false αs τs vs γs ζ φ))
    (hw : Write root π.projs (.adt T c false αs τs outs γs ζ φ) out)
    (hu : root.UnfoldedPath π.projs) (hlen : outs.length = vs.length)
    (hff : ∀ k (h₁ : k < vs.length) (h₂ : k < outs.length), vs[k].FoldFieldsKept outs[k]) :
    Value.DeadHidingKillStepsExcept D Δ Γ Ω'
      (fun P' a => Ω'.FitExempt π γs ⟨π.pos, P'⟩ a) root out := by
  intro P' ℓ α₀ a τ_p_0 τ_p w' hrd hX hh ha _
  left
  have hu' : out.UnfoldedPath π.projs := hu.write hw
  have hnoP : ∀ {v : Value} {b : Lifetime}, v.UnfoldedPath π.projs →
      ¬ v.InsideFoldedHidingAlong π.projs b := by
    rintro v b hv ⟨Q, e, S, Tau, n, αs', τs', υs', ηs', ζ', φ', hP, hrQ, -⟩
    rw [hP] at hv
    exact fit_unfolded_not_folded hv hrQ
  rcases hw.read_cases hrd with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hS, -, -, -, -⟩
  · refine ⟨P', w', hr₀, rfl, fun b hb => ?_⟩
    obtain ⟨Q, e, S, Tau, n, αs', τs', υs', ηs', ζ', φ', hP, hrQ, hb⟩ := hb
    refine ⟨Q, e, S, Tau, n, αs', τs', υs', ηs', ζ', φ', hP, ?_, hb⟩
    by_cases hQ : PathElems.Disjoint π.projs Q
    · exact (hw.read_disjoint_value hQ).mpr hrQ
    · exfalso
      simp only [PathElems.Disjoint, not_and_or, not_not] at hQ
      rcases hQ with hpq | hqp
      · exact hd.1 (hpq.trans ⟨e :: S, hP.symm⟩)
      · obtain ⟨T', hT'⟩ := hqp
        cases T' with
        | nil =>
            rw [List.append_nil] at hT'
            subst hT'
            exact hd.1 ⟨e :: S, hP.symm⟩
        | cons e' S' =>
            rw [← hT'] at hu
            exact fit_unfolded_not_folded hu hrQ
  · cases S with
    | nil => cases Read.det hS (.base rfl rfl)
    | cons e S' =>
        obtain ⟨u, hu₀, hS'⟩ := Read.cons_iff.mp hS
        cases e with
        | field k =>
            simp only [Value.childAt] at hu₀
            obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hu₀
            have hk' : k < vs.length := by omega
            have hX' : ¬ (α₀ ∈ γs ∨ ∃ γ ∈ γs, γ ∈ Ω'.chain α₀) := fun h =>
              hX ⟨rfl, ⟨_, rfl⟩, by simp, h⟩
            have hc' : (Value.adt T c false αs τs outs γs ζ φ).childAt (.field k) =
                some outs[k] := by simp [Value.childAt, hk]
            have hc : (Value.adt T c false αs τs vs γs ζ φ).childAt (.field k) =
                some vs[k] := by simp [Value.childAt, hk']
            rcases MbOrigin.hiding_append (Write.readback hw) hh with hP | hN
            · exact (hnoP hu' hP).elim
            rcases (hiding_cons hc').mp hN with ⟨_, _, _, _, _, _, _, _, he, ha'⟩ | hN
            · cases he
              rcases ha with rfl | ha
              · exact (hX' (.inl ha')).elim
              · exact (hX' (.inr ⟨a, ha', ha⟩)).elim
            obtain ⟨P₀, w, hrP₀, hwP₀, hH⟩ := (hff k hk' hk).origin hN hS'
            refine ⟨π.projs ++ .field k :: P₀, w,
              hr.append (Read.cons_iff.mpr ⟨vs[k], hc, hrP₀⟩), hwP₀, fun b hb => ?_⟩
            rcases MbOrigin.hiding_append hr hb with hP | hN'
            · exact (hnoP hu hP).elim
            refine MbOrigin.hiding_of_read (Write.readback hw) ?_
            rcases (hiding_cons hc).mp hN' with ⟨_, _, _, _, _, _, _, _, he, hb'⟩ | hN'
            · cases he
              exact (hiding_cons hc').mpr (.inl ⟨_, _, _, _, _, _, _, _, rfl, hb'⟩)
            · exact (hiding_cons hc').mpr (.inr (hH b hN'))
        | _ => simp [Value.childAt] at hu₀
  · exfalso
    obtain ⟨Q, e, S₀, Tau, n, αs', τs', υs', ηs', ζ', φ', hP, hrQ, -⟩ := hh
    rw [hS, hP, List.append_assoc, List.cons_append] at hu'
    exact fit_unfolded_not_folded hu' hrQ

/-- **Well-formedness read along a pin path**, at the mode of the root
    (`Value.WellFormed.write_pinAlong_at`, read direction): a pin path enters no node whose
    child is checked at the permissive mode. -/
theorem Value.WellFormed.read_pinAlong {Δ : TyVarCtx} {Γ : BC.LftCtx} {w old : Value}
    {P : PathElems} (hread : Read w P old) :
    ∀ {Α : BC.LftSet} {ad : Bool}, w.WellFormed D Δ Γ Α ad → w.PinAlong P →
      old.WellFormed D Δ Γ (Value.alphaAt Γ Α w P) ad := by
  have hchild : ∀ {v c : Value} {e : PathElem} {Q : PathElems}, v.PinAlong (e :: Q) →
      v.pinChildAt e = some c → c.PinAlong Q := fun hpa hc => by
    obtain ⟨c', hc', hp⟩ := Value.pinAlong_cons.mp hpa
    rw [hc] at hc'
    cases hc'
    exact hp
  induction hread with
  | base hP hv =>
      intro Α ad hwf _
      subst hP hv
      simpa only [Value.alphaAt] using hwf
  | var hv hP _ _ | cyclicMutBorrow hv hP _ _ | pinnedMutBorrow hv hP _ _
  | virtualMutLoan hv hP _ _ | bot hv hP _ _ | cyclicResLoan hv hP _ _
  | deadMutBorrow hv hP _ _ | deadShrBorrow hv hP _ _ =>
      intro Α ad _ hpa
      subst hv hP
      exact (hpa.not_none rfl).elim
  | activatedResBorrow hv hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      simp only [Value.alphaAt]
      exact ih hwf.2.1 (hchild hpa rfl)
  | activatedResLoan hv hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      simp only [Value.alphaAt]
      exact ih hwf.2.2.1 (hchild hpa rfl)
  | derefBox hv hP _ ih | fakeMutLoan hv hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      simp only [Value.alphaAt]
      exact ih hwf (hchild hpa rfl)
  | derefMutBorrow hv hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      simp only [Value.alphaAt]
      exact ih hwf.2.2.2.1 (hchild hpa rfl)
  | shrLoan hv hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      simp only [Value.alphaAt]
      exact ih hwf.2 (hchild hpa rfl)
  | @resLoan v v' v_c res vis ℓ α₀ α τ_p β₀ β τ_f τs projs Pi hv hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      cases res with
      | false => exact (hpa.not_none rfl).elim
      | true =>
          simp only [Value.alphaAt]
          exact ih hwf.2.2.2.1 (hchild hpa rfl)
  | fieldTuple hv hlookup hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwf_i := Values.WellFormed.get hwf _ hi
      rw [hget] at hwf_i
      simp only [Value.alphaAt, hlookup]
      exact ih hwf_i (hchild hpa (by simpa [Value.pinChildAt] using hlookup))
  | fieldAdt hv hlookup hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwfυs, -⟩ := hwf
      have hwf_f := Values.WellFormed.get hwfυs _ hf
      rw [hget] at hwf_f
      simp only [Value.alphaAt, hlookup]
      exact ih hwf_f (hchild hpa (by simpa [Value.pinChildAt] using hlookup))
  | fieldVariants hv hlookup hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨-, -, hwfυs⟩ := hwf
      have hwf_f := Values.WellFormed.get hwfυs _ hf
      rw [hget] at hwf_f
      simp only [Value.alphaAt, hlookup]
      exact ih hwf_f (hchild hpa (by simpa [Value.pinChildAt] using hlookup))
  | ifThenElse hv hP _ ih =>
      intro Α ad hwf hpa
      subst hv hP
      simp only [Value.alphaAt]
      exact ih hwf.1 (hchild hpa rfl)

/-- A mutable read path without bottoms is a writable pin path. -/
theorem MutRead.writeRead_pinAlong {v v' : Value} {P : PathElems} (h : MutRead v P v')
    (hbot : PathElem.bot ∉ P) : WriteRead v P v' ∧ v.PinAlong P := by
  induction h with
  | base hP hv =>
      subst hP hv
      exact ⟨.base rfl rfl, trivial⟩
  | derefBox hv hP _ ih =>
      subst hv hP
      obtain ⟨h₁, h₂⟩ := ih (by simpa using hbot)
      exact ⟨.derefBox rfl rfl h₁, Value.pinAlong_cons.mpr ⟨_, rfl, h₂⟩⟩
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      obtain ⟨h₁, h₂⟩ := ih (by simpa using hbot)
      exact ⟨.derefMutBorrow rfl rfl h₁, Value.pinAlong_cons.mpr ⟨_, rfl, h₂⟩⟩
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      obtain ⟨h₁, h₂⟩ := ih (by simpa using hbot)
      exact ⟨.fakeMutLoan rfl rfl h₁, Value.pinAlong_cons.mpr ⟨_, rfl, h₂⟩⟩
  | resLoan hv hP _ ih =>
      subst hv hP
      obtain ⟨h₁, h₂⟩ := ih (by simpa using hbot)
      exact ⟨.resLoan rfl rfl h₁, Value.pinAlong_cons.mpr ⟨_, rfl, h₂⟩⟩
  | virtualBottom hv hP _ _ =>
      subst hP
      simp at hbot
  | fieldTuple hv hg hP _ ih =>
      subst hv hP
      obtain ⟨h₁, h₂⟩ := ih (by simpa using hbot)
      exact ⟨.fieldTuple rfl hg rfl h₁, Value.pinAlong_cons.mpr ⟨_, hg, h₂⟩⟩
  | fieldAdt hv hg hP _ ih =>
      subst hv hP
      obtain ⟨h₁, h₂⟩ := ih (by simpa using hbot)
      exact ⟨.fieldAdt rfl hg rfl h₁, Value.pinAlong_cons.mpr ⟨_, hg, h₂⟩⟩

private theorem fit_append_path_nil (π : Path) : π ++ ([] : PathElems) = π := by
  cases π with
  | mk i P =>
      change (⟨i, P ++ []⟩ : Path) = ⟨i, P⟩
      rw [List.append_nil]

private theorem fit_append_path_assoc (π : Path) (P Q : PathElems) :
    (π ++ P) ++ Q = π ++ (P ++ Q) := by
  cases π with
  | mk i R =>
      change (⟨i, (R ++ P) ++ Q⟩ : Path) = ⟨i, R ++ (P ++ Q)⟩
      rw [List.append_assoc]

/-- **Restricted place evaluation across a write at its endpoint.** At a closed source, an
    evaluation with a capability that is neither `immut` nor `deref` makes no environment jump
    (`PlaceEval.local_cycles`), so writing any value at its endpoint gives an evaluation of the
    same projections, in any environment, ending at the written value. -/
theorem PlaceEval.write_end {Γ : BC.LftCtx} {Ω Ω' : Env} {π π' : Path} {v old : Value}
    {P : Projs} {k : Capa} (hp : PlaceEval Γ Ω π v P k old π') (hclosed : v.ClosedCycles)
    (hk : k ≠ .immut ∧ ∀ α, k ≠ .deref α) (new : Value) :
    ∃ (Q : PathElems) (v' : Value), π' = π ++ Q ∧ Write v Q new v' ∧
      PlaceEval Γ Ω' π v' P k new π' := by
  induction hp with
  | base hP hv =>
      subst hv
      exact ⟨[], new, (fit_append_path_nil _).symm, .base rfl rfl, .base hP rfl⟩
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .ifThenElse) trivial rfl) hk
      exact ⟨.ifThenElse :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .ifThenElse rfl rfl rfl hw,
        .ifThenElse rfl hp'⟩
  | derefBox hv hP hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .deref) trivial rfl) hk
      exact ⟨.deref :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .derefBox rfl rfl rfl hw,
        .derefBox rfl hP hp'⟩
  | derefMutBorrow hv hP hcap hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .deref) trivial rfl) hk
      exact ⟨.deref :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .derefMutBorrow rfl rfl rfl hw,
        .derefMutBorrow rfl hP hcap hp'⟩
  | derefMutBorrowDerefCapa hv hP hcap hle hi ih => exact (hk.2 _ hcap).elim
  | derefPinnedMutBorrow hv hP hcap hi ih =>
      rcases hcap with he | ⟨α, he, -⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | derefShrBorrow hv hr hcap hi ih =>
      rcases hcap with he | ⟨α, he, -⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterVirtualMutLoan hv hcap hi ih =>
      rcases hcap with he | ⟨α, he⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterSharedLoan hv hcap hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .shrLoan rfl rfl rfl hw,
        .enterSharedLoan rfl hcap hp'⟩
  | enterFakeMutLoan hv hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .fakeMutLoan rfl rfl rfl hw,
        .enterFakeMutLoan rfl hp'⟩
  | enterReservedLoan hv hcap hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .resLoan rfl rfl rfl hw,
        .enterReservedLoan rfl hcap hp'⟩
  | enterActivatedResLoan hv hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .activatedResLoan rfl rfl rfl hw,
        .enterActivatedResLoan rfl hp'⟩
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .activatedResBorrow rfl rfl rfl hw,
        .enterActivatedResBorrow rfl hp'⟩
  | cyclicMutLoan hv hr hi ih | cyclicResBorrow hv hP hcap hr hi ih =>
      subst hv
      exact hclosed.root_not_target.elim
  | enterVirtualBottom hv hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .bot) trivial rfl) hk
      exact ⟨.bot :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .bot rfl rfl rfl hw,
        .enterVirtualBottom rfl hp'⟩
  | enterDeadMutBorrow hv hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .bot) trivial rfl) hk
      exact ⟨.bot :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ,
        .deadMutBorrow rfl rfl rfl hw, .enterDeadMutBorrow rfl hp'⟩
  | enterDeadShrBorrow hv hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .bot) trivial rfl) hk
      exact ⟨.bot :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ,
        .deadShrBorrow rfl rfl rfl hw, .enterDeadShrBorrow rfl hp'⟩
  | fieldTuple hv hg hP hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .field _) trivial hg) hk
      refine ⟨.field _ :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .fieldTuple rfl hg rfl rfl hw,
        .fieldTuple rfl ?_ hP hp'⟩
      have hlt := (List.getElem?_eq_some_iff.mp hg).1
      simp [List.getElem?_set_self hlt]
  | fieldAdt hv hg hP hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .field _) trivial hg) hk
      refine ⟨.field _ :: Q, _, by simpa only [fit_append_path_assoc, List.singleton_append] using hπ, .fieldAdt rfl hg rfl rfl hw,
        .fieldAdt rfl ?_ hP hp'⟩
      have hlt := (List.getElem?_eq_some_iff.mp hg).1
      simp [List.getElem?_set_self hlt]
  | fieldVariants hv hg hP hi ih =>
      subst hv
      obtain ⟨Q, c', hπ, hw, hp'⟩ := ih (hclosed.child (e := .field _) trivial hg) hk
      refine ⟨.field _ :: Q, _,
        by simpa only [fit_append_path_assoc, List.singleton_append] using hπ,
        .fieldVariants rfl hg rfl rfl hw, .fieldVariants rfl ?_ hP hp'⟩
      have hlt := (List.getElem?_eq_some_iff.mp hg).1
      simp [List.getElem?_set_self hlt]

private theorem fit_findVarPos_cons (b : Binder) (v : Value) (Ω : Env)
    (U : Finset BC.LftConstraint) (x : String) :
    (Env.mk (.binding b v :: Ω.elems) U).findVarPos x =
      if b == .named x then some 0 else (Ω.findVarPos x).map (· + 1) := by
  change ((b, v) :: Ω.curFrame.bindings).findIdx? _ = _
  rw [List.findIdx?_cons]
  rfl

/-- `Call.findVarPos_update` of `Call/Return/Output.lean`. -/
private theorem fit_findVarPos_update (Ω : Env) (i : Nat) (v : Value) (x : String) :
    (Ω.update i v).findVarPos x = Ω.findVarPos x := by
  cases Ω with
  | mk es U =>
      induction es generalizing i with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b w =>
              cases i with
              | zero => rfl
              | succ i =>
                  change (Env.mk (.binding b w :: ((Env.mk es U).update i v).elems) U).findVarPos x =
                    (Env.mk (.binding b w :: es) U).findVarPos x
                  rw [fit_findVarPos_cons b w ((Env.mk es U).update i v) U,
                    fit_findVarPos_cons b w (Env.mk es U) U, ih]

private theorem fit_toFree_coe (l : List (Option Lifetime)) :
    (List.map BC.LftVar.toFree? do
      let a ← l
      pure (BC.LftVar.ofOpt a)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change BC.LftVar.toFree? (BC.LftVar.ofOpt a) :: (List.map BC.LftVar.toFree? do
        let a ← l
        pure (BC.LftVar.ofOpt a)) = a :: l
      rw [ih]
      simp

/-- `MutRead.write_new` of `Assign/AssignReloc.lean`. -/
private theorem fit_mutRead_write_new {w old new out : Value}
    {P : PathElems}
    (hread : MutRead w P old)
    (hwrite : Write w P new out) :
    MutRead out P new := by
  induction hread generalizing out with
  | base hP hold =>
      subst hP
      subst hold
      cases hwrite with
      | base hP hout =>
          exact MutRead.base hP hout.symm
      | _ => simp only [reduceCtorEq] at *
  | derefBox he hP _ ih =>
      subst he
      cases hwrite with
      | derefBox he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.derefBox hout hP (ih hw₂)
      | _ => simp_all
  | derefMutBorrow he hP _ ih =>
      subst he
      cases hwrite with
      | derefMutBorrow he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.derefMutBorrow hout hP (ih hw₂)
      | _ => simp_all
  | fakeMutLoan he hP _ ih =>
      subst he
      cases hwrite with
      | fakeMutLoan he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.fakeMutLoan hout hP (ih hw₂)
      | _ => simp_all
  | resLoan he hP _ ih =>
      subst he
      cases hwrite with
      | resLoan he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.resLoan hout hP (ih hw₂)
      | _ => simp_all
  | virtualBottom he hP _ ih =>
      subst he
      cases hwrite with
      | bot he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.virtualBottom hout hP (ih hw₂)
      | _ => simp_all
  | fieldTuple he hlookup hP _ ih =>
      subst he
      cases hwrite with
      | fieldTuple he₂ hlookup₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact MutRead.fieldTuple rfl (by
            simp [hi]) hP (ih hw₂)
      | _ => simp_all

  | fieldAdt he hlookup hP _ ih =>
      subst he
      cases hwrite with
      | fieldAdt he₂ hlookup₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact MutRead.fieldAdt rfl (by
            simp [hi]) hP (ih hw₂)
      | _ => simp_all

/-- **The fit of policy P before a reveal** (`reports/bc3-hcs-design-v17.md` §3.7, lemma 10;
    Revision 25): a Reorg-Subtype inside the folded value at the mutable place `p` fitting its
    fields to the declared field types (`Value.fitFoldedAdt`). It keeps the context and the BC
    view, and ends in `Env.SimInvariantFit` (with `outer_prot_forms`: the outer frames are
    unchanged): `frozen_kill_steps` of the re-derived binding is G-1
    outside `Env.FitExempt` (`Env.FrozenKillStepsV1.of_updateFitExempt`), whose dead kill-steps
    inside folded values hiding their initial lifetime are kept by the fit
    (`Value.fitWrite_deadHiding`). -/
theorem reveal_fit_construct {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut (.adt T n false (some (αs, θ₀)) τs υs γs none φ) π)
    (hm : Ω.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : Ω.UnfoldedPath π) (hbot : PathElem.bot ∉ π.projs) :
    ∃ (Ω' : Env) (υs' : List Value),
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantFit D Δ Γ Ω' π γs ∧ Ω'.toBC = Ω.toBC ∧
      Place Γ Ω' p .mut (.adt T n false (some (αs, θ₀)) τs υs' γs none φ) π ∧
      Ω'.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs' γs none φ) ∧
      Ω'.UnfoldedPath π ∧
      (∀ υ ∈ υs', ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω'.hidden → a ∈ γs) ∧
      Ω'.outFrames = Ω.outFrames ∧ (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.SimKitB D Δ Γ Ω' ∧ Env.OuterProtForms D Δ Γ Ω' ∧
      Env.OuterProtKillForms D Δ Γ Ω' ∧ Env.FksViewKillProt D Δ Γ Ω' ∧
      Env.OuterProtKillFormsH_m281I D Δ Γ Ω' ∧
      Value.FieldsFitExact D T n αs τs γs υs' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ c ∈ Ω'.upConstraints, ∀ b, BC.LftLe Γ (some c.longer) (some b) →
        ∀ υ ∈ υs', b ∉ υ.toBC.lifetimes) := by
  have hcore := hinv.toCore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hcc : Ω.ClosedCycles := hcore.closedCycles
  have hhw : Env.HiddenWf Γ Ω := hcore.hiddenWf
  have hpos := hp.findVarPos_of_closed hcc
  have hcur := Env.lt_curFrame_length_of_findVarPos hpos
  have hrE : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω.lookup π.pos = some root ∧
      Read root π.projs (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
    cases hrE with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hmr := hm root hl
  have hur := hu root hl
  obtain ⟨⟨b, root₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at he
  subst he
  have hb : b = .named p.var := Env.binder_of_findVarPos hpos hget
  subst hb
  have hmem₀ : (BC.Binder.named p.var, root₀) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hwr, hpa⟩ := hmr.writeRead_pinAlong hbot
  have hrwf : root₀.WellFormed D Δ (Env.hctx Γ Ω) ∅ := hwf.bindingsWf _ hmem₀
  have hnwf := Value.WellFormed.read_pinAlong hrd hrwf hpa
  have hnwf₀ := hnwf
  obtain ⟨T_d, hT, -⟩ := hnwf₀
  obtain ⟨υs', hsubN, hfitO, hexO, halO, hwfO, -, hresN, hacN, hlenO, hffO, -, hvkO⟩ :=
    Value.fitFoldedAdt hD hwf (BC.Ctx.Le.refl _) hT hrE hnwf (hwf.allLive_read_hctx hrE)
      (hrE.hiddenLive_hctx Γ) (hrE.anchorsDead_of_hiddenWf hhw hbot)
  obtain ⟨out, hw⟩ := read_write_exists hrd (.adt T n false (some (αs, θ₀)) τs υs' γs none φ)
  have hto' : (Value.adt T n false (some (αs, θ₀)) τs υs' γs none φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).toBC := by
    simp only [Value.toBC]
  have hfit_notHid : ∀ υ ∈ υs', ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω.hidden → a ∈ γs := by
    intro υ hυ a ha hah
    by_contra hγ
    have hvis := hmr.visibleAlong hur hbot
    have hnot : a ∉ (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).toBC.lifetimes :=
      fun hmemA => by
        have h₁ : a ∈ Ω.hidden.toFinset ∩ root₀.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hrd.toBC_lifetimes_subset hvis hmemA⟩
        rw [hhw.2.2.1 p.var root₀ hmem₀] at h₁
        exact Finset.notMem_empty a h₁
    simp only [Value.toBC] at hnot
    have hkey := BC.not_mem_fieldTypes_lifetimes (T_d := T_d) (n := n)
      (γs := γs.map some) hnot (fun h => hγ (by
        obtain ⟨g, hg, he⟩ := List.mem_map.mp h
        cases he
        exact hg))
    refine hkey _ ?_ ha
    convert hfitO υ hυ using 2
    exact fit_toFree_coe αs
  have hp2V_fit : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update π.pos out).bindings →
      Env.CurHiddenPinned2V Γ (Ω.update π.pos out) := by
    intro hbindings
    have hconsΩ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hp2V₀ : Env.CurHiddenPinned2V Γ Ω := hconsΩ ▸ hinv.curHiddenPinned2V
    have hheq' : (Ω.update π.pos out).hidden = Ω.hidden := hbindings.hidden_eq
    have hprot' : Env.prot Γ Ω ⊆ Env.prot Γ (Ω.update π.pos out) :=
      (Env.prot_congr rfl hheq'.symm hbindings.anchors_eq.symm).subset
    have hresB' : BindingsResKept Ω.bindings (Ω.update π.pos out).bindings := by
      rw [Env.bindings_update Ω π.pos out hget]
      exact BindingsResKept.set hget (hw.resKept_of fun r hr => by
        obtain rfl := Read.det hr hwr.toRead
        exact hresN)
    refine hp2V₀.transport ?_ (fun a ha => hheq' ▸ ha) hprot'
    rintro ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w' hr' hnotcur ⟨x, root', hb', hal'⟩ ha'
    have haΩ : a ∈ Ω.hidden := hheq' ▸ ha'
    have hc : Ω.chain a = (Ω.update π.pos out).chain a :=
      Env.chain_congr hheq'.symm hbindings.anchors_eq.symm a
    have hrd' : Read root' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr' with
      | base hl' hrd' =>
          have hlk : (Ω.update π.pos out).lookup pos = some root' := by simp [Env.lookup, hb']
          rw [Option.some.inj (hl'.symm.trans hlk)] at hrd'
          exact hrd'
    obtain ⟨⟨b₀, v⟩, hsb, hb, -, hsub_v, -, -, -⟩ :=
      List.Forall₂.exists_of_getElem?_right hbindings.forall₂ hb'
    simp only at hb
    subst hb
    have hvl : v.VmlLive (Env.hctx Γ Ω) :=
      VmlLive.of_allValidLifetimes (hwf.allLive _ (List.mem_of_getElem? hsb))
    -- Step 1: obtain a source borrow at `(pos, P₁)` with the same loan `ℓ` and live view `some a`
    obtain ⟨P₁, w₁, hrP₁⟩ : ∃ P₁ w₁, Read v P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) := by
      by_cases hpeq : pos = π.pos
      · subst hpeq
        rw [hget] at hsb
        obtain ⟨hx_eq, rfl⟩ := Prod.mk.inj (Option.some.inj hsb)
        obtain rfl : x = p.var := BC.Binder.named.inj hx_eq.symm
        rw [Env.bindings_update Ω π.pos out hget,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        rcases Write.read_cases hw hrd' with ⟨-, hr₀⟩ | ⟨S, rfl, hRS⟩ | ⟨S, hπ, hSne, old_u, hold_u, hwo⟩
        · exact ⟨P', w', hr₀⟩
        · cases S with
          | nil => cases Read.det hRS (.base rfl rfl)
          | cons e S' =>
              obtain ⟨c', hc', hrc'⟩ := Read.cons_iff.mp hRS
              cases e with
              | field k =>
                  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa [Value.childAt] using hc')
                  have hk : k < υs.length := by omega
                  have hvl_k : υs[k].VmlLive (Env.hctx Γ Ω) := fun Q α' α'' inner τ_f τs' hrQ =>
                    hvl (π.projs ++ .field k :: Q) α' α'' inner τ_f τs'
                      (hrd.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrQ))
                  rcases hvkO k hk hk' hvl_k S' ℓ α₀ a τ_p_0 τ_p w' hrc' with
                    ⟨P_k, w_k, hr_k, -⟩ | hfb | hrf | ho
                  · exact ⟨π.projs ++ .field k :: P_k, w_k,
                      hrd.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr_k)⟩
                  · obtain ⟨Q, e', R, u, hS', hu, hfb⟩ := hfb
                    exfalso
                    refine hal' (π.projs ++ .field k :: Q) e' R u (by rw [hS']; simp)
                      (hw.readback.append (.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl hu)) ?_
                    cases u with
                    | bot o _ => cases o with | none => simp [Value.IsForgetBlocker] at hfb | some _ => trivial
                    | deadMutBorrow _ _ _ _ _ o => cases o with | none => simp [Value.IsForgetBlocker] at hfb | some _ => trivial
                    | deadShrBorrow _ _ _ o => cases o with | none => simp [Value.IsForgetBlocker] at hfb | some _ => trivial
                    | virtualMutLoan | cyclicResLoan => trivial
                    | _ => simp [Value.IsForgetBlocker] at hfb
                  · obtain ⟨Q, e', R, u, r, hS', hu, hf⟩ := hrf
                    exfalso
                    refine hal' (π.projs ++ .field k :: Q) e' R u (by rw [hS']; simp)
                      (hw.readback.append (.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl hu)) ?_
                    cases u with
                    | resLoan res =>
                        simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
                        obtain ⟨-, rfl⟩ := hf
                        trivial
                    | _ => simp [Value.resLoanFlag] at hf
                  · exfalso
                    have haγ : a ∈ γs := hfit_notHid _ (List.getElem_mem hk') a
                      (Value.InOpenBC.mem_toBC hrc' ho) haΩ
                    exact hal' π.projs (.field k) S'
                      (.adt T n false (some (αs, θ₀)) τs υs' γs none φ) rfl hw.readback
                      ⟨a, by simp [Value.ownHidden, Value.foldInfo, haγ], .inl rfl⟩
              | _ => simp [Value.childAt] at hc'
        · cases S with
          | nil => exact absurd rfl hSne
          | cons e S' =>
              obtain ⟨w₁, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwo
              exact ⟨P', w₁, hold_u⟩
      · rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (Ne.symm hpeq)] at hb'
        rw [hb'] at hsb
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hsb)
        exact ⟨P', w', hrd'⟩
    -- Step 2: `pinOriginW` yields a pinnable source borrow with the same loan `ℓ`
    obtain ⟨P₂, α₁, τ₁, w₂, hrP₂, hpP₂, hrl⟩ :=
      (hsub_v.pinOriginW (fun η => η = a ∨ η ∈ (Ω.update π.pos out).chain a) hvl).2 P' ℓ α₀
        (some a) τ_p_0 τ_p w' hrd' (fun Q₁ e Q₂ u hP hu hb => hal' Q₁ e Q₂ u hP hu hb.1)
    have hkeep := hbindings.keep_of_resKept hinv.toNoP3 hresB' pos _ v root' hsb hb'
    have hpin₂ : Ω.PinnablePath a ⟨pos, P₂⟩ := by
      refine ⟨x, v, hsb, fun Q₁ e Q₂ u hP hu hblk => ?_⟩
      rw [hc] at hblk
      by_cases hid : u.resLoanId = none
      · exact hpP₂ Q₁ e Q₂ u hP hu ⟨hblk, hid⟩
      · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
        obtain ⟨R₁, e', R₂, u', hR, hu', hr'⟩ := hrl r ⟨Q₁, e, Q₂, u, hP, hu, hr⟩
        exact hkeep r Q₁ R₁ u u' hu (Value.resLoanFlag_of_pinBlocks hr hblk) hu'
          (Value.resLoanFlag_of_not_pinBlocks hr' (hal' R₁ e' R₂ u' hR hu'))
    -- Step 3: `borrowUnique` identifies the two source borrows
    have hr₁ : EnvRead Ω ⟨pos, P₁⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) :=
      .base (by simp [Env.lookup, hsb]) hrP₁
    have hr₂ : EnvRead Ω ⟨pos, P₂⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₂) :=
      .base (by simp [Env.lookup, hsb]) hrP₂
    have hPeq : P₁ = P₂ := (congrArg Path.projs (hwf.toWellFormed.borrowUnique hr₁ hr₂ rfl rfl)).symm
    subst hPeq
    have hcur₀ : ¬ Ω.OutsideCurFrame ⟨pos, P₁⟩ := by
      intro hout
      apply hnotcur
      unfold Env.OutsideCurFrame at hout ⊢
      change (Ω.update π.pos out).curFrame.bindings.length ≤ pos
      rw [Env.curFrame_bindings_length_update]
      exact hout
    exact ⟨⟨pos, P₁⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₁, hcur₀, hpin₂⟩
  have hfv_fit : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update π.pos out).bindings →
      Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update π.pos out) := by
    intro hbindings
    have hconsΩ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hF₀ : Env.FksViewHidUnprot_m112D D Δ Γ Ω := hconsΩ ▸ hinv.fksViewHidUnprot
    have hp2₀ : Ω.HiddenPinned2 Γ := hconsΩ ▸ hinv.hiddenPinned2.real
    have hheq' : (Ω.update π.pos out).hidden = Ω.hidden := hbindings.hidden_eq
    have hPeq : Env.prot Γ Ω = Env.prot Γ (Ω.update π.pos out) :=
      Env.prot_congr_perm rfl fun p => by rw [hbindings.anchors_eq]
    have hle' : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Ω.update π.pos out)) := by
      rw [hbindings.hctx_eq (Env.upConstraints_update ..)]
      exact BC.Ctx.Le.refl _
    have hresB' : BindingsResKept Ω.bindings (Ω.update π.pos out).bindings := by
      rw [Env.bindings_update Ω π.pos out hget]
      exact BindingsResKept.set hget (hw.resKept_of fun r hr => by
        obtain rfl := Read.det hr hwr.toRead
        exact hresN)
    have hfc := hbindings.forgetContextKillSteps' hD hinv.toNoP3 (Env.upConstraints_update ..)
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr' hnv hne hnp
    obtain ⟨pos, P'⟩ := π'
    obtain ⟨b, v', htgt, hrd'⟩ : ∃ b v', (Ω.update π.pos out).bindings[pos]? = some (b, v') ∧
        Read v' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr' with
      | base hl' hrd' =>
          obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl'
          simp only at hv
          subst hv
          exact ⟨b, v', htgt, hrd'⟩
    obtain ⟨⟨b₀, v⟩, hsrc, hb, -, hsub_v, -, -, -⟩ :=
      List.Forall₂.exists_of_getElem?_right hbindings.forall₂ htgt
    simp only at hb
    subst hb
    have hvl : v.VmlLive (Env.hctx Γ Ω) :=
      VmlLive.of_allValidLifetimes (hwf.allLive _ (List.mem_of_getElem? hsrc))
    have hsubj' : α₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) ∨
        a ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) := by
      rcases hnp with ⟨hh, hnpα, -⟩ | ⟨hah, hnpa, -⟩
      · exact .inl (Finset.mem_sdiff.mpr ⟨hh, hnpα⟩)
      · exact .inr (Finset.mem_sdiff.mpr ⟨hah, hnpa⟩)
    have hforget : (b₀ = .anon ∨ v'.ForgetBlockedAlong P' ∨
        ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
          P' = Q ++ e :: R ∧ Read v' Q u ∧ u.resLoanFlag = some (r, false)) →
        HasType D Δ ((Env.hctx Γ (Ω.update π.pos out)).killOpt (some a)) ∅ w' τ_p := fun hctx =>
      HasType.mono (BC.Ctx.Le.kill hle' _)
        (hfc pos b₀ v' htgt P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd'
          (hsubj'.imp id fun h => ⟨a, rfl, h⟩) hctx)
    have hkeptNonVis : ∀ (P : PathElems) (w : Value),
        Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        (b₀ = .anon ∨ ¬ v.VisibleAlong P) → w.toBC = w'.toBC →
        (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b) →
        HasType D Δ ((Env.hctx Γ (Ω.update π.pos out)).killOpt (some a)) ∅ w' τ_p := by
      intro P w hrP hvis hwP hH
      have hnv₀ : ¬ Ω.VisiblePath ⟨pos, P⟩ := by
        rintro ⟨x, u, hu, hvu⟩
        change Ω.bindings[pos]? = _ at hu
        rw [hsrc] at hu
        cases hu
        rcases hvis with h | h
        · cases h
        · exact h hvu
      have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
            ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ α₀) ∨
          (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
            ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ a) := by
        have hch_lift : ∀ {β : Lifetime}, ¬ (Ω.update π.pos out).InsideFoldedHidingChain ⟨pos, P'⟩ β →
            ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ β := fun {β} hex hi => hex (by
          have hcβ : Ω.chain β = (Ω.update π.pos out).chain β :=
            Env.chain_congr hheq'.symm hbindings.anchors_eq.symm β
          rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
          · obtain ⟨b₁, v₁, h₁, ha₁⟩ := Env.insideFoldedHiding_iff_along.mp hi
            rw [hsrc] at h₁
            cases h₁
            exact (Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hH β ha₁⟩).chain
          · obtain ⟨b₁, v₁, h₁, ha₁⟩ := Env.insideFoldedHiding_iff_along.mp hi
            rw [hsrc] at h₁
            cases h₁
            exact Env.InsideFoldedHidingChain.iff_exists.mpr
              (.inr ⟨η, hcβ ▸ hη, Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hH η ha₁⟩⟩))
        rcases hnp with ⟨hh, hnpα, hex⟩ | ⟨hah, hnpa, hex⟩
        · exact .inl ⟨by rwa [← hheq'], by rwa [hPeq], hch_lift hex⟩
        · exact .inr ⟨by rwa [← hheq'], by rwa [hPeq], hch_lift hex⟩
      have hk := HasType.mono (BC.Ctx.Le.kill hle' _)
        (hF₀ ⟨pos, P⟩ ℓ α₀ a τ_p_0 τ_p w (.base (by simp [Env.lookup, hsrc]) hrP) hnv₀ hne hnp₀)
      unfold HasType at hk ⊢
      rwa [hwP] at hk
    rcases hnp with ⟨hh, hnpα, hex⟩ | ⟨hah, hnpa, hex⟩
    · have hα₀ : α₀ ∈ Ω.hidden := by
        rw [← hheq']
        exact List.mem_toFinset.mp hh
      have hsrcPin : ∀ (x : String) (P : PathElems) (α₁ : Option Lifetime) (τ₁ : BC.Ty)
          (w : Value), Ω.bindings[pos]? = some (.named x, v) →
          Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w) →
          v.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P → False := fun x P α₁ τ₁ w hx hrP hpP =>
        hnpα (hPeq ▸ hp2₀ ⟨pos, P⟩ ℓ α₀ α₁ τ_p_0 τ₁ w
          (.base (by simp [Env.lookup, hx]) hrP) ⟨x, v, hx, hpP⟩ hα₀)
      have hc : Ω.chain α₀ = (Ω.update π.pos out).chain α₀ :=
        Env.chain_congr hheq'.symm hbindings.anchors_eq.symm α₀
      rcases hsub_v.mbOrigin (fun η => η = α₀ ∨ η ∈ (Ω.update π.pos out).chain α₀) hvl P'
          ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ w' hrd' rfl with
        ⟨P, w, hrP, hwP, hH, -, -⟩ | ⟨P, α₁, τ₁, w, hrP, hpP, hrl⟩ | hfb | ⟨a', ha, hh'⟩
      · by_cases hvis : b₀ = .anon ∨ ¬ v.VisibleAlong P
        · exact hkeptNonVis P w hrP hvis hwP hH
        · simp only [not_or, not_not] at hvis
          obtain ⟨hnamed, hva⟩ := hvis
          cases b₀ with
          | anon => exact absurd rfl hnamed
          | named x =>
              exact (hsrcPin x P (some a) τ_p w hsrc hrP (hva.pinnableAlong
                (UnfoldedClean.of_wellFormed hD (hwf.mono_allowDead.bindingsWf _
                  (List.mem_of_getElem? hsrc))))).elim
      · cases b₀ with
        | anon => exact hforget (.inl rfl)
        | named x =>
            by_cases hRL : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value)
                (r : LoanId), P = P₁ ++ e :: P₂ ∧ Read v P₁ u ∧ u.resLoanFlag = some (r, false)
            · obtain ⟨P₁, e, P₂, u, r, hP, hu, hf⟩ := hRL
              have hid : u.resLoanId = some r := by
                cases u with
                | resLoan res =>
                    simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
                    simp [Value.resLoanId, hf.1]
                | _ => simp [Value.resLoanFlag] at hf
              obtain ⟨Q₁, e', Q₂, u', hQ, hu', hr'⟩ := hrl r ⟨P₁, e, P₂, u, hP, hu, hid⟩
              obtain ⟨res', hf'⟩ := Value.resLoanFlag_of_resLoanId hr'
              cases res' with
              | false => exact hforget (.inr (.inr ⟨Q₁, e', Q₂, u', r, hQ, hu', hf'⟩))
              | true =>
                  exact (hbindings.keep_of_resKept hinv.toNoP3 hresB' pos _ v v' hsrc htgt r P₁ Q₁
                    u u' hu hf hu' hf').elim
            · refine (hsrcPin x P α₁ τ₁ w hsrc hrP fun P₁ e P₂ u hP hu hblk => ?_).elim
              rw [hc] at hblk
              by_cases hid : u.resLoanId = none
              · exact hpP P₁ e P₂ u hP hu ⟨hblk, hid⟩
              · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
                exact hRL ⟨P₁, e, P₂, u, r, hP, hu, Value.resLoanFlag_of_pinBlocks hr hblk⟩
      · exact hforget (.inr (.inl hfb))
      · refine absurd (Env.InsideFoldedHidingChain.iff_exists.mpr ?_) hex
        rcases ha with rfl | hη
        · exact .inl (Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh'⟩)
        · exact .inr ⟨a', hη, Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh'⟩⟩
    · have haΩ : a ∈ Ω.hidden := by
        rw [← hheq']
        exact List.mem_toFinset.mp hah
      have hfromSrc : ∀ (P : PathElems) (w : Value),
          Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → w.toBC = w'.toBC →
          (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b) →
          HasType D Δ ((Env.hctx Γ (Ω.update π.pos out)).killOpt (some a)) ∅ w' τ_p := by
        intro P w hrP hwP hH
        by_cases hvis : b₀ = .anon ∨ ¬ v.VisibleAlong P
        · exact hkeptNonVis P w hrP hvis hwP hH
        · simp only [not_or, not_not] at hvis
          obtain ⟨hnamed, hva⟩ := hvis
          cases b₀ with
          | anon => exact absurd rfl hnamed
          | named x =>
              exfalso
              exact hhw.not_mem_named (List.mem_of_getElem? hsrc) a
                (Read.toBC_lifetimes_subset hrP hva (by simp [Value.toBC, BC.Ty.lifetimes])) haΩ
      by_cases hpeq : pos = π.pos
      · subst hpeq
        rw [hget] at hsrc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsrc)
        rw [Env.bindings_update Ω π.pos out hget,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at htgt
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj htgt)
        rcases Write.read_cases hw hrd' with ⟨hdj, hr₀⟩ | ⟨S, rfl, hRS⟩ | ⟨S, hπ, hSne, old_u, hold_u, hwo⟩
        · refine hfromSrc P' w' hr₀ rfl fun b hb => ?_
          obtain ⟨Q, e, R, T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, hP', hrQ, hbη⟩ := hb
          have hdisQ : ¬ π.projs <+: Q ∧ ¬ Q <+: π.projs := by
            refine ⟨fun hpre => hdj.1 (hpre.trans (by rw [hP']; exact List.prefix_append _ _)), ?_⟩
            rintro ⟨t, ht⟩
            cases t with
            | nil =>
                simp only [List.append_nil] at ht
                subst ht
                exact hdj.1 (by rw [hP']; exact List.prefix_append _ _)
            | cons e₀ t' =>
                have hvisπ := hmr.visibleAlong hur hbot
                rw [← ht] at hvisπ
                obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hrQ (e₀ :: t')).mp hvisπ
                simp [Value.VisibleAlong] at hvo
          exact ⟨Q, e, R, T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, hP',
            (Write.read_disjoint_value hw hdisQ).mpr hrQ, hbη⟩
        · cases S with
          | nil => cases Read.det hRS (.base rfl rfl)
          | cons e S' =>
              obtain ⟨c', hc', hrc'⟩ := Read.cons_iff.mp hRS
              cases e with
              | field k =>
                  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa [Value.childAt] using hc')
                  have hk : k < υs.length := by omega
                  have hvl_k : υs[k].VmlLive (Env.hctx Γ Ω) := fun Q α' α'' inner τ_f τs' hrQ =>
                    hvl (π.projs ++ .field k :: Q) α' α'' inner τ_f τs'
                      (hrd.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrQ))
                  rcases hvkO k hk hk' hvl_k S' ℓ α₀ a τ_p_0 τ_p w' hrc' with
                    ⟨P_k, w_k, hr_k, hw_k, hH_k, -, -, -⟩ | hfb | hrf | ho
                  · refine hfromSrc (π.projs ++ .field k :: P_k) w_k
                      (hrd.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr_k)) hw_k ?_
                    intro b hb
                    obtain ⟨Q, e', R, T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, hP', hrQ, hbη⟩ := hb
                    rcases List.append_eq_append_iff.mp hP' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
                    · cases t with
                      | nil =>
                          simp only [List.append_nil, List.nil_append] at ht1 ht2
                          subst ht1
                          cases Read.det hrQ hrd
                          exact ⟨π.projs, .field k, S', T, n, some (αs, θ₀), τs, υs', γs, none, φ,
                            rfl, hw.readback, hbη⟩
                      | cons e₀ t' =>
                          simp only [List.cons_append, List.cons.injEq] at ht2
                          obtain ⟨rfl, ht2'⟩ := ht2
                          rw [ht1] at hrQ
                          obtain ⟨m, hm, hmQ⟩ := hrQ.split
                          cases Read.det hm hrd
                          obtain ⟨d, hd, hdm⟩ := Read.cons_iff.mp hmQ
                          simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hd
                          subst hd
                          obtain ⟨Q', e'', R', T₂, n₂, hdr₂, τs₂, vs₂, ηs₂, ζ₂, φ₂, hS', hrQ', hbη'⟩ :=
                            hH_k b ⟨t', e', R, T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, ht2', hdm, hbη⟩
                          exact ⟨π.projs ++ .field k :: Q', e'', R', T₂, n₂, hdr₂, τs₂, vs₂, ηs₂,
                            ζ₂, φ₂, by rw [hS']; simp,
                            hw.readback.append (.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl hrQ'),
                            hbη'⟩
                    · cases t with
                      | nil =>
                          simp only [List.append_nil, List.nil_append] at ht1 ht2
                          subst ht1
                          cases Read.det hrQ hrd
                          exact ⟨π.projs, .field k, S', T, n, some (αs, θ₀), τs, υs', γs, none, φ,
                            rfl, hw.readback, hbη⟩
                      | cons e₀ t' =>
                          have hvisπ := hmr.visibleAlong hur hbot
                          rw [ht1] at hvisπ
                          obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hrQ (e₀ :: t')).mp hvisπ
                          simp [Value.VisibleAlong] at hvo
                  · obtain ⟨Q, e', R, u, hS', hu, hfb⟩ := hfb
                    exact hforget (.inr (.inl ⟨π.projs ++ .field k :: Q, e', R, u,
                      by rw [hS']; simp,
                      hw.readback.append (.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl hu), hfb⟩))
                  · obtain ⟨Q, e', R, u, r, hS', hu, hrf⟩ := hrf
                    exact hforget (.inr (.inr ⟨π.projs ++ .field k :: Q, e', R, u, r,
                      by rw [hS']; simp,
                      hw.readback.append (.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl hu), hrf⟩))
                  · exfalso
                    have haγ : a ∈ γs := hfit_notHid _ (List.getElem_mem hk') a
                      (Value.InOpenBC.mem_toBC hrc' ho) haΩ
                    exact hex ⟨π, .field k, S', T, n, some (αs, θ₀), τs, υs', γs, none, φ, rfl, rfl,
                      .base (Env.lookup_update_self hl) hw.readback, .inl haγ⟩
              | _ => simp [Value.childAt] at hc'
        · exfalso
          have hvisπ := hmr.visibleAlong hur hbot
          rw [hπ] at hvisπ
          cases S with
          | nil => exact absurd rfl hSne
          | cons _ _ =>
              obtain ⟨w₁, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwo
              exact hhw.not_mem_named hmem₀ a
                (Read.toBC_lifetimes_subset hold_u ((Read.visibleAlong_append hold_u _).mp hvisπ).1
                  (by simp [Value.toBC, BC.Ty.lifetimes])) haΩ
      · rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (Ne.symm hpeq)] at htgt
        rw [htgt] at hsrc
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hsrc)
        exact hfromSrc P' w' hrd' rfl fun _ h => h
  obtain ⟨hr, hinv', hto, hrsub, hW, hheq, hanc, hkit⟩ :=
    hinv.subtypeAtFit hget hwr hpa hw hsubN halO hto' (fun _ => hwfO)
      (by simp [Value.initLfts]) (γs := γs)
      (fun hbd => Env.FrozenKillStepsV1.of_updateFitExempt hD hinv hget hcur hbd π γs
        (Value.fitWrite_deadHiding hrd hw hur hlenO hffO)
        (hw.resKept_of fun r hr => by
          obtain rfl := Read.det hr hwr.toRead
          exact hresN))
      hcur hresN hacN hfv_fit hp2V_fit
  have hl' : (Ω.update π.pos out).lookup π.pos = some out := Env.lookup_update_self hl
  refine ⟨Ω.update π.pos out, υs', hr, hinv', hto, ?_, ?_, ?_, ?_,
    Env.outFrames_update_of_lt Ω π.pos out hcur, fun a ha => by rwa [hheq] at ha,
    hanc, ?_, hkit,
    Env.OuterProtForms.of_outerSame (Ω' := Ω.update π.pos out)
      (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
      (Env.curFrame_bindings_length_update Ω π.pos out)
      (fun j hj => by rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (by omega)])
      (fun a => by rw [hheq]) hanc,
    Env.OuterProtKillForms.of_outerSame (Ω' := Ω.update π.pos out)
      (by simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms)
      (Env.curFrame_bindings_length_update Ω π.pos out)
      (fun j hj => by rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (by omega)])
      (fun a => by rw [hheq]) hanc,
    Env.FksViewKillProt.of_outerSame (Ω' := Ω.update π.pos out)
      (by simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt)
      (Env.curFrame_bindings_length_update Ω π.pos out)
      (fun j hj => by rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (by omega)])
      (fun a => by rw [hheq]) hanc,
    /- round m287A: P2-K-H at the fit state (the fit rewrites one current-frame binding) -/
    Env.OuterProtKillFormsH_m281I.of_outerSame (Ω' := Ω.update π.pos out)
      (by simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH)
      (Env.curFrame_bindings_length_update Ω π.pos out)
      (fun j hj => by rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (by omega)])
      (fun a => by rw [hheq]) hanc, hexO, Env.upConstraints_update .., ?_⟩
  · cases hp with
    | @base i v hf hlv hpe =>
        obtain ⟨Q, v', hπ, hwv, hpe'⟩ := hpe.write_end (Ω' := Ω.update π.pos out)
          (hcc.root hlv) ⟨(by intro h; cases h), (by intro α h; cases h)⟩
          (.adt T n false (some (αs, θ₀)) τs υs' γs none φ)
        have hpi : π.pos = i := by rw [hπ]; rfl
        have hQ : Q = π.projs := by rw [hπ]; simp
        subst hQ hpi
        rw [hlv] at hl
        cases hl
        cases Write.det hwv hw
        refine .base (by rw [fit_findVarPos_update]; exact hf) hl' ?_
        rw [hW]
        exact hpe'
  · intro root' hr'
    rw [hl'] at hr'
    cases hr'
    exact fit_mutRead_write_new hmr hw
  · intro root' hr'
    rw [hl'] at hr'
    cases hr'
    exact hur.write hw
  · intro υ hυ a ha hah
    rw [hheq] at hah
    exact hfit_notHid υ hυ a ha hah
  · intro Γ₀ hvf b hbm P name w hrv
    rw [Env.bindings_update Ω π.pos out hget] at hbm
    rcases List.mem_or_eq_of_mem_set hbm with hbm | rfl
    · exact hvf b hbm hrv
    · exact Call.subtype_preserves_var_frozen hrsub (hvf _ hmem₀) hrv
  · intro c hc b hle υ hυ hb
    rw [Env.upConstraints_update] at hc
    have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.upWf
    obtain ⟨y, hy, hyl⟩ := hle.live_right c.longer rfl (hup₀.1 c hc).2
    cases hy
    have hbγ : b ∉ γs := fun hγ =>
      hhw.not_live b (hrE.hidden_subset b (by simp [Value.hidden, hγ])) hyl
    have hvis := hmr.visibleAlong hur hbot
    have hnot : b ∉ (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).toBC.lifetimes :=
      fun hmemA => hup₀.2.1 c hc b hle p.var root₀ hmem₀ (hrd.toBC_lifetimes_subset hvis hmemA)
    simp only [Value.toBC] at hnot
    have hkey := BC.not_mem_fieldTypes_lifetimes (T_d := T_d) (n := n)
      (γs := γs.map some) hnot (fun h => hbγ (by
        obtain ⟨g, hg, he⟩ := List.mem_map.mp h
        cases he
        exact hg))
    refine hkey _ ?_ hb
    convert hfitO υ hυ using 2
    exact fit_toFree_coe αs

/-- `reveal_fit_prepare_kit` with `outer_prot_forms`, its live half (F-OUT2) and the gate G₂ of
    `frozen_kill_steps` (P2-K) at the fit state (the fit rewrites one binding of the current frame,
    keeping the hidden lifetimes and the anchor pairs; round m287A: and P2-K-H, which
    `unfold_plain_sim_fit` takes as `hdoH`). Round m252B: the anchor pairs are stated
    kept both ways (an iff; before, only `Ω.anchors ⊆ Ω'.anchors`), for the member fact at the
    reveal (`Env.SimInvariant.unfoldMembers_m252B`). -/
theorem reveal_fit_prepare_kitO {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut (.adt T n false (some (αs, θ₀)) τs υs γs none φ) π)
    (hm : Ω.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : Ω.UnfoldedPath π) (hbot : PathElem.bot ∉ π.projs) :
    ∃ (Ω' : Env) (υs' : List Value) (φ' : Bool),
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantFit D Δ Γ Ω' π γs ∧ Ω'.toBC = Ω.toBC ∧
      Place Γ Ω' p .mut (.adt T n false (some (αs, θ₀)) τs υs' γs none φ') π ∧
      Ω'.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs' γs none φ') ∧
      Ω'.UnfoldedPath π ∧
      (∀ υ ∈ υs', ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω'.hidden → a ∈ γs) ∧
      (∀ υ ∈ υs', ∀ a ∈ υ.initLfts, a ∈ Ω'.hidden →
        a ∈ γs ∨ a ∈ Env.prot (Γ.extend γs []) Ω') ∧
      Ω'.outFrames = Ω.outFrames ∧ (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.SimKitB D Δ Γ Ω' ∧ Env.OuterProtForms D Δ Γ Ω' ∧
      Env.OuterProtKillForms D Δ Γ Ω' ∧ Env.FksViewKillProt D Δ Γ Ω' ∧
      Env.OuterProtKillFormsH_m281I D Δ Γ Ω' ∧
      Value.FieldsFitExact D T n αs τs γs υs' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ c ∈ Ω'.upConstraints, ∀ b, BC.LftLe Γ (some c.longer) (some b) →
        ∀ υ ∈ υs', b ∉ υ.toBC.lifetimes) := by
  -- round m25: the fit is always run (its fields fit the declared types exactly, the basis of
  -- the own-view lemma at the unfold); the fit keeps the header and the anchor
  obtain ⟨Ω', υs', hr, hinv', hto, hp', hm', hu', hH, hout, hhid, hanc, hvars, hkit, hdo, hdoK,
      hdoV, hdoH, hex, hupEq, hup_υ⟩ := reveal_fit_construct hinv hp hm hu hbot
  exact ⟨Ω', υs', φ, hr, hinv', hto, hp', hm', hu', hH,
    reveal_initLfts hinv' hp' hm' hu' hbot hH hup_υ, hout, hhid, hanc, hvars, hkit, hdo, hdoK, hdoV,
    hdoH, hex, hupEq, hup_υ⟩

/-- **Policy P before a reveal** (Reorg-Unfold, Eval-Match-Adt), fused with the unfold
    (`reports/bc3-hcs-design-v17.md`, Revision 25): the folded value about to be unfolded at a
    mutable place is brought, by reorganizations that keep the context and the BC view, to a
    form whose fields' BC views mention no lifetime hidden by another folded value; their
    initial lifetimes hidden by another folded value are then protected once `γ⃗` is live
    (`reveal_initLfts`, no pin needed). These are the hypotheses of `unfold_plain_sim_fit`. The
    reorganized environment satisfies `sim_inv` except FKS at the positions the fit itself may
    kill (`Env.SimInvariantFit`, `Env.FitExempt`), which the unfold makes vacuous. The header of
    the folded value and the path are kept. -/
theorem reveal_fit_prepare_kit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut (.adt T n false (some (αs, θ₀)) τs υs γs none φ) π)
    (hm : Ω.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : Ω.UnfoldedPath π) (hbot : PathElem.bot ∉ π.projs) :
    ∃ (Ω' : Env) (υs' : List Value) (φ' : Bool),
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantFit D Δ Γ Ω' π γs ∧ Ω'.toBC = Ω.toBC ∧
      Place Γ Ω' p .mut (.adt T n false (some (αs, θ₀)) τs υs' γs none φ') π ∧
      Ω'.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs' γs none φ') ∧
      Ω'.UnfoldedPath π ∧
      (∀ υ ∈ υs', ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω'.hidden → a ∈ γs) ∧
      (∀ υ ∈ υs', ∀ a ∈ υ.initLfts, a ∈ Ω'.hidden →
        a ∈ γs ∨ a ∈ Env.prot (Γ.extend γs []) Ω') ∧
      Ω'.outFrames = Ω.outFrames ∧ (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      (∀ q ∈ Ω.anchors, q ∈ Ω'.anchors) ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.SimKitB D Δ Γ Ω' := by
  obtain ⟨Ω', υs', φ', hr, hinv', hto, hp', hm', hu', hH, hH₂, hout, hhid, hanc, hvars, hkit, -, -,
    -, -, -, -, -⟩ := reveal_fit_prepare_kitO hinv hp hm hu hbot
  exact ⟨Ω', υs', φ', hr, hinv', hto, hp', hm', hu', hH, hH₂, hout, hhid,
    fun q hq => (hanc q).mpr hq, hvars, hkit⟩

/-- See `reveal_fit_prepare_kit`. -/
theorem reveal_fit_prepare {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut (.adt T n false (some (αs, θ₀)) τs υs γs none φ) π)
    (hm : Ω.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : Ω.UnfoldedPath π) (hbot : PathElem.bot ∉ π.projs) :
    ∃ (Ω' : Env) (υs' : List Value) (φ' : Bool),
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantFit D Δ Γ Ω' π γs ∧ Ω'.toBC = Ω.toBC ∧
      Place Γ Ω' p .mut (.adt T n false (some (αs, θ₀)) τs υs' γs none φ') π ∧
      Ω'.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs' γs none φ') ∧
      Ω'.UnfoldedPath π ∧
      (∀ υ ∈ υs', ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω'.hidden → a ∈ γs) ∧
      (∀ υ ∈ υs', ∀ a ∈ υ.initLfts, a ∈ Ω'.hidden →
        a ∈ γs ∨ a ∈ Env.prot (Γ.extend γs []) Ω') ∧
      Ω'.outFrames = Ω.outFrames ∧ (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      (∀ q ∈ Ω.anchors, q ∈ Ω'.anchors) ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', υs', φ', hr, hinv', hto, hp', hm', hu', hH, hI, hout, hhid, hanc, hvars, -⟩ :=
    reveal_fit_prepare_kit hinv hp hm hu hbot
  exact ⟨Ω', υs', φ', hr, hinv', hto, hp', hm', hu', hH, hI, hout, hhid, hanc, hvars⟩

end BorrowCheck.LLBCA

end
