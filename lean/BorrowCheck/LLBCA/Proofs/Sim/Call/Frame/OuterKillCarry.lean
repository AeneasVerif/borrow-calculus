module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.WalkCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover

/-!
# The carried kill-steps across an outer-frame retargeting

The kill-steps half of `Env.KillCarry` across one Reorg-Subtype rewriting a named binding of
any frame (`Env.KillStepsCarry.of_subtype`), by the positional dichotomy of the subtyping
(`Subtype.invisibleKeptAt`): every mutable borrow of the result BC does not see is kept from a
borrow of the source, whose carried clause transports, or is residual
(`Value.RetargetResidualAt`): at a visible position of a content the subtyping re-derives, or
kept live where the result asks the live form. Only the residual borrows are left to the step's
producer, the outer-frame P7d′ (`reports/bc3-hcs-design-v16.md` §6.7, G3 fix F2). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: the borrows of `v'` at `P'`, a subtype of `v` in `Γ`, that the positional
    dichotomy (`Subtype.invisibleKeptAt`) does not tie to a borrow of `v` with the same
    `frozen_kill_steps` obligations: a borrow at a visible position of a content carrying a
    hiding evidence, or a live borrow kept from `v` whose position in `v'` asks the live form. -/
def Value.RetargetResidualAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v v' : Value)
    (P' : PathElems) (s : MutBorrowSig) : Prop :=
  (∃ nh, v'.EvidenceBorrowAt D Δ Γ P' s nh) ∨
    (v.KeptBorrowAt v' P' s false ∧ s.α ≠ none ∧ v'.InsideFoldedNotHidingAlong P' s.α₀)

/-- The bindings of the frames at depth `k` are those of the environment, shifted by the frames
    above. -/
theorem Env.getElem?_iterate_outFrames (k : Nat) (Ω : Env) (p : Nat) :
    (Env.outFrames^[k] Ω).bindings[p]? = Ω.bindings[p + Call.Env.outOffset k Ω]? := by
  induction k generalizing Ω p with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih, Env.outFrames_bindings]
      simp only [Call.Env.outOffset]
      rw [Env.bindings_eq_curFrame_append Ω, List.getElem?_append_right (by omega)]
      congr 1
      omega

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The carried clauses below a named binding rewritten by a subtyping**, in one frame: the
    kept borrows take the clause of their source borrow (the same signature, folded ancestors
    hiding `α₀` kept, the live form asked only where the source asks it), the residual ones are
    `hres`. -/
theorem Env.CallerKillStepsBelow.of_subtype {Γ G : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Λ : Finset LoanId} {E : Env} {p : Nat} {x : String} {root out : Value}
    (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hget : E.bindings[p]? = some (.named x, root))
    (hsub : Subtype D Δ G ∅ Λ root out) (hcl : root.UnfoldedClean)
    (hres : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ out.VisibleAlong S →
      E.curFrame.bindings.length ≤ p → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ out.InsideFoldedHidingAlong S α₀) →
      Value.RetargetResidualAt D Δ G root out S ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α = none ∨ out.InsideFoldedNotHidingAlong S α₀) →
          HasType D Δ (Γ.extend X []) ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w' τ_p)) :
    Env.CallerKillStepsBelow D Δ Γ F X (E.update p out) ⟨p, []⟩ := by
  have hget' : (E.update p out).bindings[p]? = some (.named x, out) := by
    rw [Env.bindings_update _ _ _ hget, List.getElem?_set_self]
    exact (List.getElem?_eq_some_iff.mp hget).1
  have hl : E.lookup p = some root := by simp [Env.lookup, hget]
  intro S ℓ α₀ α τ_p_0 τ_p w' hr hnv hout hF hfr hfold
  have hrd : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    cases hr with
    | base hl' hrd =>
        change (E.update p out).lookup p = _ at hl'
        rw [Env.lookup_update_self hl] at hl'
        cases hl'
        simpa using hrd
  have hnvA : ¬ out.VisibleAlong S := fun hv => hnv ⟨x, out, hget', by simpa using hv⟩
  have hout' : E.curFrame.bindings.length ≤ p := by
    have h := hout
    unfold Env.OutsideCurFrame at h
    rw [Env.curFrame_bindings_length_update] at h
    exact h
  have hfoldA : α = none ∨ ¬ out.InsideFoldedHidingAlong S α₀ :=
    hfold.imp_right fun hn hi => hn ((Env.insideFoldedHiding_iff_along
      (π := (⟨p, []⟩ : Path) ++ S)).mpr ⟨_, out, hget', by simpa using hi⟩)
  have hNHA : ∀ {a}, (E.update p out).InsideFoldedNotHiding ((⟨p, []⟩ : Path) ++ S) a →
      out.InsideFoldedNotHidingAlong S a := fun hc => by
    obtain ⟨x', u, hu, hnu⟩ := Env.insideFoldedNotHiding_iff_along.mp hc
    change (E.update p out).bindings[p]? = some (BC.Binder.named x', u) at hu
    rw [hget'] at hu
    cases hu
    simpa using hnu
  have hresC := fun hres' => hres S ℓ α₀ α τ_p_0 τ_p w' hrd hnvA hout' hF hfr hfoldA hres'
  have hfin : ∀ hres', ((α = none ∨ (E.update p out).InsideFoldedNotHiding ((⟨p, []⟩ : Path) ++ S) α₀) →
      HasType D Δ (Γ.extend X []) ∅ w' τ_p) ∧
      (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w' τ_p) := fun hres' =>
    ⟨fun hc => (hresC hres').1 (hc.imp_right hNHA), (hresC hres').2⟩
  obtain ⟨nh, hk | he⟩ := hsub.invisibleKeptAt hcl S ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ w' hrd rfl
    hnvA
  · by_cases hcov : nh = true ∨ α = none ∨ ¬ out.InsideFoldedNotHidingAlong S α₀
    · obtain ⟨P, w, hrP, hnP, hwP, hH, hNH⟩ := hk
      change w.toBC = w'.toBC at hwP
      have hread : EnvRead E ⟨p, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrP
      have hnvis : ¬ E.VisiblePath ⟨p, P⟩ := by
        rintro ⟨x', u, hu, hvu⟩
        change E.bindings[p]? = _ at hu
        rw [hget] at hu
        cases hu
        exact hnP hvu
      have hfold₀ : α = none ∨ ¬ E.InsideFoldedHiding ⟨p, P⟩ α₀ := by
        refine hfoldA.imp_right fun hn hi => hn ?_
        obtain ⟨b₀, u, hu, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
        change E.bindings[p]? = _ at hu
        rw [hget] at hu
        cases hu
        exact hH α₀ hiu
      obtain ⟨hlive, hkill⟩ := hpre ⟨p, P⟩ ℓ α₀ α τ_p_0 τ_p w hread hnvis hout' hF hfr hfold₀
      have hty : ∀ {Θ : BC.LftCtx}, HasType D Δ Θ ∅ w τ_p → HasType D Δ Θ ∅ w' τ_p := by
        intro Θ h
        unfold HasType at h ⊢
        rwa [hwP] at h
      refine ⟨fun hc => hty (hlive ?_), fun hα => hty (hkill hα)⟩
      rcases hc with hc | hc
      · exact .inl hc
      have hnu := hNHA hc
      rcases hcov with hc' | hc' | hc'
      · exact .inr ((Env.insideFoldedNotHiding_iff_along (π := ⟨p, P⟩)).mpr
          ⟨x, root, hget, hNH hc' hnu⟩)
      · exact .inl hc'
      · exact absurd hnu hc'
    · simp only [not_or, Bool.not_eq_true, not_not] at hcov
      obtain ⟨rfl, hα, hnh⟩ := hcov
      exact hfin (.inr ⟨hk, hα, hnh⟩)
  · exact hfin (.inl ⟨nh, he⟩)

/-- **The carried kill-steps across a subtyping of a named binding of any frame.** The binding
    `x` at `i` holds `root`, rewritten into `out`, with the same BC view, by a subtyping in any
    context `G`. At every depth the kept borrows take their source clause
    (`Env.CallerKillStepsBelow.of_subtype`); the residual ones, of a tracked initial lifetime, in
    the frames below the current one there, are `hres`. -/
theorem Env.KillStepsCarry.of_subtype {L Φ : Nat → Finset Lifetime} {Ξ G : BC.LftCtx}
    {Λ : Finset LoanId} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hsub : Subtype D Δ G ∅ Λ root out) (hcl : root.UnfoldedClean)
    (hto : out.toBC = root.toBC) (hK : Env.hctx Ξ Ω = Env.hctx Ξ (Ω.update i out))
    (hres : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ out.VisibleAlong S →
      (Env.outFrames^[k] Ω).curFrame.bindings.length + Env.outOffset k Ω ≤ i →
      α₀ ∈ L k → α₀ ∉ (Env.hctx Ξ Ω).thaw.frozen →
      (α = none ∨ ¬ out.InsideFoldedHidingAlong S α₀) →
      Value.RetargetResidualAt D Δ G root out S ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α = none ∨ out.InsideFoldedNotHidingAlong S α₀) →
          HasType D Δ ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) ∅ w' τ_p) ∧
        (α ≠ none →
          HasType D Δ (((Env.hctx Ξ Ω).thaw.extend Ω.hidden []).killOpt (some α₀)) ∅ w' τ_p)) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, []⟩ root := .base hl (Read.base rfl rfl)
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (Write.base rfl rfl) rfl
  refine Env.KillStepsCarry.one_write hr hw (fun _ => by rw [hto]; exact BC.Subtype.refl' _) hK ?_
    (.inr hto)
  intro k F hF hk π' hp hq
  obtain ⟨-, hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  obtain ⟨p, P⟩ := π'
  change P = [] at hq
  change p + Env.outOffset k Ω = i at hp
  subst hq
  cases hw' with
  | @base _ v' _ hwr hE =>
  have hv' : v' = out := by
    cases hwr with
    | base _ h => exact h
    | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
  subst hv'
  rw [hE]
  have hgetk : (Env.outFrames^[k] Ω).bindings[p]? = some (.named x, root) := by
    rw [Env.getElem?_iterate_outFrames, hp]
    exact hget
  exact Env.CallerKillStepsBelow.of_subtype hk.toRun hgetk hsub hcl
    fun S ℓ α₀ α τ_p_0 τ_p w' hrd hnv hcur hF' hfr hfold hres' =>
      hres k S ℓ α₀ α τ_p_0 τ_p w' hrd hnv (by change _ ≤ p at hcur; omega) (Finset.mem_sdiff.mp (hF hF')).1 hfr
        hfold hres'

/-- **The outer-view clauses below a named binding rewritten by a subtyping**, in one frame
    (twin of `Env.CallerKillStepsBelow.of_subtype`): a kept borrow takes the clause of its source
    borrow (same signature, hence same lifetimes), a borrow with a hiding evidence is `hres`. -/
theorem Env.CallerKillStepsVBelow.of_subtype {P : Lifetime → Lifetime → Prop} {Θ G : BC.LftCtx}
    {Λ : Finset LoanId} {E : Env} {p : Nat} {x : String} {root out : Value}
    (hpre : Env.CallerKillStepsV D Δ P Θ E)
    (hget : E.bindings[p]? = some (.named x, root))
    (hsub : Subtype D Δ G ∅ Λ root out) (hcl : root.UnfoldedClean)
    (hres : ∀ (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read out S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ out.VisibleAlong S →
      E.curFrame.bindings.length ≤ p → P α₀ a →
      (∃ nh, out.EvidenceBorrowAt D Δ G S ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ nh) →
      HasType D Δ (Θ.killOpt (some a)) ∅ w' τ_p) :
    Env.CallerKillStepsVBelow D Δ P Θ (E.update p out) ⟨p, []⟩ := by
  have hget' : (E.update p out).bindings[p]? = some (.named x, out) := by
    rw [Env.bindings_update _ _ _ hget, List.getElem?_set_self]
    exact (List.getElem?_eq_some_iff.mp hget).1
  have hl : E.lookup p = some root := by simp [Env.lookup, hget]
  intro S ℓ α₀ a τ_p_0 τ_p w' hr hnv hout hP
  have hrd : Read out S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
    cases hr with
    | base hl' hrd =>
        change (E.update p out).lookup p = _ at hl'
        rw [Env.lookup_update_self hl] at hl'
        cases hl'
        simpa using hrd
  have hnvA : ¬ out.VisibleAlong S := fun hv => hnv ⟨x, out, hget', by simpa using hv⟩
  have hout' : E.curFrame.bindings.length ≤ p := by
    have h := hout
    unfold Env.OutsideCurFrame at h
    rw [Env.curFrame_bindings_length_update] at h
    exact h
  obtain ⟨nh, hk | he⟩ := hsub.invisibleKeptAt hcl S ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ w' hrd
    rfl hnvA
  · obtain ⟨Q, w, hrQ, hnQ, hwQ, -, -⟩ := hk
    change w.toBC = w'.toBC at hwQ
    have hnvis : ¬ E.VisiblePath ⟨p, Q⟩ := by
      rintro ⟨x', u, hu, hvu⟩
      change E.bindings[p]? = _ at hu
      rw [hget] at hu
      cases hu
      exact hnQ hvu
    have h := hpre ⟨p, Q⟩ ℓ α₀ a τ_p_0 τ_p w (.base hl hrQ) hnvis hout' hP
    unfold HasType at h ⊢
    rwa [hwQ] at h
  · exact hres S ℓ α₀ a τ_p_0 τ_p w' hrd hnvA hout' hP ⟨nh, he⟩

/-- **The carried outer-view kill-steps across a subtyping of a named binding of any frame**
    (twin of `Env.KillStepsCarry.of_subtype`): the kept borrows take their source clause, the
    borrows with a hiding evidence, in the frames below the current one there, are `hres`. -/
theorem Env.KillStepsCarryV.of_subtype {L Φ : Nat → Finset Lifetime} {Ξ G : BC.LftCtx}
    {Λ : Finset LoanId} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hsub : Subtype D Δ G ∅ Λ root out) (hcl : root.UnfoldedClean)
    (hto : out.toBC = root.toBC) (hK : Env.hctx Ξ Ω = Env.hctx Ξ (Ω.update i out))
    (hres : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value),
      Read out S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ out.VisibleAlong S →
      (Env.outFrames^[k] Ω).curFrame.bindings.length + Env.outOffset k Ω ≤ i →
      ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ (a ∈ L k ∧ a ∉ Φ k)) →
      (∃ nh, out.EvidenceBorrowAt D Δ G S ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ nh) →
      HasType D Δ (((Env.hctx Ξ Ω).thaw.extend Ω.hidden []).killOpt (some a)) ∅ w' τ_p) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, []⟩ root := .base hl (Read.base rfl rfl)
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (Write.base rfl rfl) rfl
  refine Env.KillStepsCarryV.of_tracked_m290B fun k Pr hPr hk => ?_
  have hk' := hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω)
  refine (Env.CallerKillStepsV.iterate_write k hr hw
    (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) (fun π' hp hq hw' => ?_) hk').mono
    (fun _ _ => id) (Env.hctx_run_le_thaw hK)
  obtain ⟨p, P⟩ := π'
  change P = [] at hq
  change p + Env.outOffset k Ω = i at hp
  subst hq
  cases hw' with
  | @base _ v' _ hwr hE =>
  have hv' : v' = out := by
    cases hwr with
    | base _ h => exact h
    | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
  subst hv'
  rw [hE]
  have hgetk : (Env.outFrames^[k] Ω).bindings[p]? = some (.named x, root) := by
    rw [Env.getElem?_iterate_outFrames, hp]
    exact hget
  exact Env.CallerKillStepsVBelow.of_subtype hk' hgetk hsub hcl
    fun S ℓ α₀ a τ_p_0 τ_p w' hrd hnv hcur hP hev =>
      hres k S ℓ α₀ a τ_p_0 τ_p w' hrd hnv (by change _ ≤ p at hcur; omega) (hPr α₀ a hP) hev

/-- **`Env.KillCarry` across the outer-frame P7d′ step** (`Env.SimInvariant.outerSubtypeWalk`):
    a subtyping of the named binding `x` at `i` rewriting the content `c` of its typed container
    `K` at `Q` into `c'` by the walk `t`, keeping the hidden lifetimes and the anchor pairs. The
    kill-steps from `Env.KillStepsCarry.of_subtype` (the residual borrows `hres`), the revealed
    payloads from `Env.RevealCarry.walk` (P37 (b), `hP37b`), the frozen hidden lifetimes from
    `Env.FrzCarry.walk`, the outer-view kill-steps from `Env.KillStepsCarryV.of_subtype` (the
    borrows with a hiding evidence `hresV`). The lemma has no caller; its outer forms (`ho`) and
    its anchor carry (`hanch`, round m167B) are premises. (Its former hypothesis
    `hnew`, the header-relative stored parts, is retired with H, `KillCarry.lean`.) -/
theorem Env.KillCarry.outerSubtypeWalk {L Φ : Nat → Finset Lifetime} {Ξ G : BC.LftCtx}
    {Λ : Finset LoanId} {Ω : Env} {i : Nat} {x : String} {root out K c c' : Value}
    {Q : PathElems} {e : PathElem} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, ∃ Α ad, p.2.WellFormed D Δ (Env.hctx Ξ.thaw Ω) Α ad)
    (hah : ∀ p ∈ Ω.bindings, p.2.AnchorsHidden)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hK : Read root Q K)
    (hctK : K.IsContentContainer) (hKc : K.childAt e = some c)
    (hw : Write root (Q ++ [e]) c' out) (t : Value.WalkTree c c')
    (hsub : Subtype D Δ G ∅ Λ root out) (hcl : root.UnfoldedClean)
    (hheq : (Ω.update i out).hidden = Ω.hidden) (haeq : (Ω.update i out).anchors = Ω.anchors)
    (hP37b : ∀ k Pc x, t.Crossed Pc → Read c Pc x → c.ForgetFreeAlong Pc →
      ∀ a ∈ x.hardInitLfts, a ∉ L k)
    (hFz : ∀ k, ∀ a ∈ L k, a ∉ (Env.hctx Ξ.thaw Ω).frozen)
    (hres : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ out.VisibleAlong S →
      (Env.outFrames^[k] Ω).curFrame.bindings.length + Env.outOffset k Ω ≤ i →
      α₀ ∈ L k → α₀ ∉ (Env.hctx Ξ Ω).thaw.frozen →
      (α = none ∨ ¬ out.InsideFoldedHidingAlong S α₀) →
      Value.RetargetResidualAt D Δ G root out S ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α = none ∨ out.InsideFoldedNotHidingAlong S α₀) →
          HasType D Δ ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) ∅ w' τ_p) ∧
        (α ≠ none →
          HasType D Δ (((Env.hctx Ξ Ω).thaw.extend Ω.hidden []).killOpt (some α₀)) ∅ w' τ_p))
    (hresV : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value),
      Read out S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ out.VisibleAlong S →
      (Env.outFrames^[k] Ω).curFrame.bindings.length + Env.outOffset k Ω ≤ i →
      ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ (a ∈ L k ∧ a ∉ Φ k)) →
      (∃ nh, out.EvidenceBorrowAt D Δ G S ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ nh) →
      HasType D Δ (((Env.hctx Ξ Ω).thaw.extend Ω.hidden []).killOpt (some a)) ∅ w' τ_p)
    (ho : Env.OuterFormsCarry D Δ L Ξ Ω Ξ (Ω.update i out))
    (hanch : Env.AnchCarryP_m155I L Ω (Ω.update i out)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨K₀, K', hK₀, hwK, hwo⟩ := Write.split hw
  obtain rfl : K = K₀ := Read.det hK hK₀
  have hctK' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hctK
  have hr : EnvRead Ω ⟨i, Q⟩ K := .base hl hK
  have hwE : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwo rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hheq]) (fun p => by rw [haeq])
  have hold : Env.KillCarryOld D Δ L Φ Ξ Ω Ξ (Ω.update i out) := by
    refine ⟨Env.KillStepsCarry.of_subtype hget hsub hcl (Write.toBC_through hw hK hctK)
        (hctx Ξ).symm hres,
      (Env.RevealCarry.walk hD hwf hah hr hctK hKc hwK hwE t hP37b hFz (hctx Ξ.thaw)).mono
        fun _ => Finset.sdiff_subset,
      Env.FrzCarry.walk hr hctK' hwE (fun p hp => by rw [haeq]; exact hp),
      .ofReal (Env.KillStepsCarryV.of_subtype hget hsub hcl (Write.toBC_through hw hK hctK)
        (hctx Ξ).symm hresV), hanch⟩
  exact Env.KillCarry.ofOld hold ho

end BorrowCheck.LLBCA.Call

end
