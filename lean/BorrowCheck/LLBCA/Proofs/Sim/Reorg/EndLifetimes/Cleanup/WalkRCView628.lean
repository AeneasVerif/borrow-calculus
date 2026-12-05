module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkRC614
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel

/-!
# The views of RC-W's realized content (rounds m620A / m625A; moved in round m628A)

Proof-only. Moved verbatim (names unchanged) from `Cleanup/WalkRCKind620.lean` to this module BELOW
`ExitLive`, so that the exit's RC-X anchor gate (`RCA623.arlTopGate_m628A`) can use them:
* the views of the realized content's subjects are not hidden (`M620A.subj_view`, E3: a hidden view
  is `α₀` or in its chain by (HF), hence an existential of a fold on its path hiding the chain);
* the container of an opaque pin child has no visible child (`M620A.Comp.noVis`, `Comp.notArl`);
* ANCH-N at a visible activated reserved loan (`M620A.anch_arl_m625A`, with m624C's views argument
  `M620A.anchW_of_view_m625A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
namespace M620A

open Classical M614I

variable {D : BC.DeclCtx}

/-- **(E3) the views of the realized content are not hidden** (round m620A): after the run at the
    container `X` (at a VISIBLE position `Q`), a mutable borrow at a pin path of the realized content
    with a hidden unprotected initial lifetime `α₀`, off the folds hiding its chain, has a view that
    is not hidden: a hidden view is live, below `α₀`, so `α₀` or in its chain (HF,
    `M614I.hiddenFloor_live`), hence an existential of a fold on its path (`M614I.ec_views`) — a fold
    hiding the chain. -/
theorem subj_view {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root out X c c' : Value} {Q S₁ : PathElems} {e : PathElem}
    {κ : BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hrX : Read root Q X) (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c)
    (hcomp : Comp D X e κ)
    (hwc : Write root (Q ++ [e]) c' out) (hto' : c'.toBC = κ) (hsat : Sat D c')
    (h0 : Carry0 D Δ Γ Ω (Ω.update i out))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hpin : c'.PinAlong S₁) (hdS : Read c' S₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hα' : α₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out))
    (hex : ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e :: S₁⟩ α₀) :
    ∀ b, α = some b → b ∉ (Ω.update i out).hidden := by
  obtain ⟨-, hinv', -, -, -, -, -, -, -, -⟩ := h0
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hinv'.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := bindings_update_self hget
  have hl' : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget']
  have hmem' : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget'
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  obtain ⟨hcomp', hpc', -, -, -⟩ := Comp.set_self (c' := c') hpc hcomp
  have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
  have hcc' : (X.setChildTuD e c').childAt e = some c' := Value.pinChildAt_childAt hpc'
  have hrM : Read out (Q ++ e :: S₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') :=
    hwQ.readback.append (Read.cons_iff.mpr ⟨c', hcc', hdS⟩)
  have hvQ' : out.VisibleAlong Q :=
    (Write.visibleAlong_iff hwQ _ (fun e S h => by
      have := congrArg List.length h
      simp at this)).mpr hvQ
  rintro b rfl hb
  obtain ⟨Α₁, hwfM⟩ := (hwf'.bindingsWf _ hmem').read hrM hD
  have hlive : b ∈ (Env.hctx Γ (Ω.update i out)).live :=
    (Env.hctx_live_mem_iff Γ (Ω.update i out) b).mpr (.inr hb)
  have hyc := hiddenFloor_live hinv'.hiddenWf hwfM.1 hα' hlive
  obtain ⟨Q', k, R, T, n, hdr, τs, vs, ηs, ζ, φ, hpath, hrQ, hη⟩ :=
    ec_views (hinv'.hiddenWf.2.2.1 x out hmem') hwQ.readback hvQ' hpc' hcomp' hto' hsat hpin hdS hb
  refine hex ⟨⟨i, Q'⟩, .field k, R, T, n, hdr, τs, vs, ηs, ζ, φ, rfl, hpath, .base hl' hrQ, ?_⟩
  rcases hyc with rfl | hc
  · exact .inl hη
  · exact .inr ⟨b, hη, hc⟩

/-! ### RC-W's container, ANCH-N (rounds m620A / m625A) -/

/-- The container of an opaque pin child (`M614I.Comp`) has no visible child, nor has it after its
    content is replaced; it is an activated reserved loan or not one, either way after the
    replacement too. -/
theorem Comp.noVis {X : Value} {e : PathElem} {κ : BC.Ty} (h : Comp D X e κ) (c' : Value) :
    (∀ e', X.visibleChildAt e' = none) ∧ ∀ e', (X.setChildTuD e c').visibleChildAt e' = none := by
  rcases h with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -, -, -⟩
  · cases X with
    | activatedResBorrow α τ_p β τ_f u =>
        exact ⟨fun e' => by simp [Value.visibleChildAt],
          fun e' => by simp [Value.setChildTuD, Value.visibleChildAt]⟩
    | activatedResLoan α τ_p τ_c β τ_f u =>
        exact ⟨fun e' => by simp [Value.visibleChildAt],
          fun e' => by simp [Value.setChildTuD, Value.visibleChildAt]⟩
    | _ => simp [Value.actStored] at hs
  · exact ⟨fun e' => by simp [Value.visibleChildAt],
      fun e' => by simp [Value.setChildTuD, Value.visibleChildAt]⟩

/-- A container with an opaque pin child that is no activated reserved loan stays none after the
    replacement. -/
theorem Comp.notArl {X : Value} {e : PathElem} {κ : BC.Ty} (h : Comp D X e κ)
    (hX : ∀ a τ_p τ_c β τ_f d, X ≠ .activatedResLoan a τ_p τ_c β τ_f d) (c' : Value) :
    ∀ a τ_p τ_c β τ_f d, X.setChildTuD e c' ≠ .activatedResLoan a τ_p τ_c β τ_f d := by
  rcases h with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -, -, -⟩
  · cases X with
    | activatedResBorrow α τ_p β τ_f u =>
        intro a τ_p' τ_c' β' τ_f' d he
        simp [Value.setChildTuD] at he
    | activatedResLoan α τ_p τ_c β τ_f u => exact absurd rfl (hX α τ_p τ_c β τ_f u)
    | _ => simp [Value.actStored] at hs
  · intro a τ_p' τ_c' β' τ_f' d he
    simp [Value.setChildTuD] at he

/-! ### ANCH-N at a visible activated reserved loan container (round m625A) -/

/-- No strict prefix of `P` reads a folded ADT value of `v` (round m625A). -/
def NoFoldAlong_m625A (v : Value) (P : PathElems) : Prop :=
  ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (T : String) (n : Nat)
    (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    P = P₁ ++ e :: P₂ → ¬ Read v P₁ (.adt T n false h τs vs ηs ζ φ)

theorem noFold_nil_m625A (v : Value) : NoFoldAlong_m625A v [] := by
  intro P₁ e P₂ T n h τs vs ηs ζ φ hP
  simp at hP

/-- A child step out of a node that is no folded ADT value. -/
theorem noFold_cons_m625A {v c : Value} {e : PathElem} {P : PathElems}
    (hv : ∀ T n h τs vs ηs ζ φ, v ≠ .adt T n false h τs vs ηs ζ φ)
    (hc : v.childAt e = some c) (hP : NoFoldAlong_m625A c P) :
    NoFoldAlong_m625A v (e :: P) := by
  intro P₁ e' P₂ T n h τs vs ηs ζ φ hPe hr
  cases P₁ with
  | nil => exact hv T n h τs vs ηs ζ φ (Read.det (.base rfl rfl) hr)
  | cons e₁ P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hPe
      obtain ⟨rfl, hPe⟩ := hPe
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hc] at hd
      cases hd
      exact hP P₁ e' P₂ T n h τs vs ηs ζ φ hPe hrd

/-- A visible path passes no folded ADT value. -/
theorem noFold_of_visible_m625A :
    ∀ {v : Value} {P : PathElems}, v.VisibleAlong P → NoFoldAlong_m625A v P
  | v, [], _ => noFold_nil_m625A v
  | _, e :: _, hv => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      refine noFold_cons_m625A (fun T n h τs vs ηs ζ φ he => ?_)
        (Value.childAt_of_visibleChildAt hc) (noFold_of_visible_m625A hcv)
      subst he
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hc

/-- Concatenation at a read node. -/
theorem noFold_append_m625A {v u : Value} {Q P : PathElems} (h₁ : NoFoldAlong_m625A v Q)
    (hr : Read v Q u) (h₂ : NoFoldAlong_m625A u P) : NoFoldAlong_m625A v (Q ++ P) := by
  intro P₁ e P₂ T n h τs vs ηs ζ φ hP hu
  rcases List.append_eq_append_iff.mp hP with ⟨a', rfl, h2⟩ | ⟨c', h1, h2⟩
  · obtain ⟨v', hv', hu'⟩ := Read.split hu
    rw [Read.det hv' hr] at hu'
    exact h₂ a' e P₂ T n h τs vs ηs ζ φ h2 hu'
  · cases c' with
    | nil =>
        simp only [List.append_nil] at h1
        subst h1
        obtain rfl := Read.det hr hu
        exact h₂ [] e P₂ T n h τs vs ηs ζ φ (by simpa using h2.symm) (.base rfl rfl)
    | cons c₀ c'' => exact h₁ P₁ c₀ c'' T n h τs vs ηs ζ φ h1 hu

/-- A path passing no folded value lies inside no folded value hiding anything. -/
theorem not_ifhc_of_noFold_m625A {Ω : Env} {π : Path} {b : BC.Binder} {root : Value}
    {α₀ : Lifetime} (hget : Ω.bindings[π.pos]? = some (b, root))
    (h : NoFoldAlong_m625A root π.projs) : ¬ Ω.InsideFoldedHidingChain π α₀ := by
  rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, -⟩
  obtain ⟨b', v, hb, hrv⟩ := EnvRead.iff_bindings.mp hr
  rw [hpos, hget] at hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  exact h π_f.projs e S T n αs τs υs ηs ζ φ hprojs hrv

/-- **The closing step of the views argument** (m624C's `M624C.anchW_of_view`, kernel-checked
    there; ported, round m625A): a borrow with `α₀` live in `Γ^Ω`, a VALID view below `α₀`, and a
    non-hidden view when `α₀` is hidden-unprotected, has `α₀ ∈ Γ.live ∪ prot` or the view `none`. -/
theorem anchW_of_view_m625A {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {α₀ : Lifetime}
    {α : Option Lifetime} (hα₀ : α₀ ∈ (Env.hctx Γ Ω).live)
    (hval : BC.LftValid (Env.hctx Γ Ω) α)
    (hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀))
    (hnh : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ∀ b, α = some b → b ∉ Ω.hidden) :
    α₀ ∈ Γ.live ∪ Env.prot Γ Ω ∨ α = none := by
  rcases (Env.hctx_live_mem_iff Γ Ω α₀).mp hα₀ with hl | hh
  · exact .inl (Finset.mem_union_left _ hl)
  · by_cases hp : α₀ ∈ Env.prot Γ Ω
    · exact .inl (Finset.mem_union_right _ hp)
    · have hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω :=
        Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh, hp⟩
      cases α with
      | none => exact .inr rfl
      | some y =>
          exfalso
          have hy : y ∈ (Env.hctx Γ Ω).live := by
            rcases hval with h | h
            · cases h
            · exact h
          have hyh : y ∈ Ω.hidden := by
            rcases hiddenFloor_live hhw hle hα hy with rfl | hc
            · exact hh
            · unfold Env.chain at hc
              exact List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
          exact hnh hα y rfl hyh

/-- **ANCH-N at RC-W's visible activated reserved loan** (round m625A): every mutable borrow at a
    structural path of the (peeled) given-back value realized at a VISIBLE activated reserved loan
    `X` of a current-frame root has `α₀ ∈ Γ.live ∪ prot` or the view `none`. It is a borrow of the
    realized content at a pin path (the peel's wrappers are visible) passing no folded value, so off
    the folds hiding its chain; the run gives it a non-hidden view when `α₀` is hidden-unprotected
    (`hin`, `M620A.subj_view`), and the views argument closes (`anchW_of_view_m625A`, from the
    target's well-formedness: `α₀` live, the view valid and below `α₀`). -/
theorem anch_arl_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root out c' : Value} {Q : PathElems} {a' : Option Lifetime} {τ_p' τ_c' : BC.Ty}
    {β' : Option Lifetime} {τ_f' : BC.Ty}
    (hinv' : Env.SimInvariantCore D Δ Γ (Ω.update i out))
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hvQ : root.VisibleAlong Q)
    (hwQ : Write root Q (.activatedResLoan a' τ_p' τ_c' β' τ_f' c') out)
    (hin : ∀ (S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (σ_p_0 σ_p : BC.Ty) (u : Value), c'.PinAlong S →
      Read c' S (.mutBorrow ℓ β₀ β σ_p_0 σ_p u) →
      β₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) →
      ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ .loan :: S⟩ β₀ →
      ∀ b, β = some b → b ∉ (Ω.update i out).hidden) :
    ∀ a τ_p₁ τ_c₁ β τ_f γ v,
      (Value.activatedResLoan a' τ_p' τ_c' β' τ_f' c').peelW_m155I =
        .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) →
      ∀ R ℓ α₀ α τ_p_0 τ_p w, v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        α₀ ∈ Γ.live ∪ Env.prot Γ Ω ∨ α = none := by
  intro a τ_p₁ τ_c₁ β τ_f γ v he R ℓ α₀ α τ_p_0 τ_p w hR hrM
  simp only [Value.peelW_m155I, Value.activatedResLoan.injEq] at he
  obtain ⟨-, -, -, -, -, hc'⟩ := he
  /- back from the peel: a fake loan at a visible path of `c'`, a borrow at a visible path of its
     given-back value -/
  obtain ⟨Z, x₀, hrZ, hvZ, hpx, h1, h2⟩ := Read.peelW_back_vis_m160A (root := c') (Q' := [])
    (by rw [hc']; exact .base rfl rfl) (Value.visibleAlong_nil _)
  obtain ⟨v₀, rfl, hv₀⟩ := (Value.peelW_inv_m160A h1 h2).2.1 γ v hpx
  obtain ⟨R₀, y, hrR₀, hvR₀, hpy, h1', h2'⟩ := Read.peelW_back_vis_m160A (root := v₀) (Q' := R)
    (by rw [hv₀]; exact hrM) (by rw [hv₀]; exact hR.visibleAlong_m151D)
  obtain ⟨w₀, rfl, -⟩ := (Value.peelW_inv_m160A h1' h2').2.2 ℓ α₀ α τ_p_0 τ_p w hpy
  have hfv : (Value.fakeMutLoan γ v₀).childAt .loan = some v₀ := by simp [Value.childAt]
  have hrS : Read c' (Z ++ .loan :: R₀) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) :=
    hrZ.append (Read.cons_iff.mpr ⟨v₀, hfv, hrR₀⟩)
  have hpin : c'.PinAlong (Z ++ .loan :: R₀) :=
    Value.PinAlong.append_read
      (Value.pinAlong_cons.mpr ⟨v₀, rfl, Value.PinAlong.of_visibleAlong hvR₀⟩)
      (Value.PinAlong.of_visibleAlong hvZ) hrZ
  /- the borrow in the target -/
  have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hinv'.core.wellFormedAndLive
  have hD : D.WellFormed := hwf'.declsWf
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := bindings_update_self hget
  have hl' : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget']
  have hmem' : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget'
  have hca : (Value.activatedResLoan a' τ_p' τ_c' β' τ_f' c').childAt .loan = some c' := by
    simp [Value.childAt]
  have hrM' : Read out (Q ++ .loan :: (Z ++ .loan :: R₀)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) :=
    hwQ.readback.append (Read.cons_iff.mpr ⟨c', hca, hrS⟩)
  obtain ⟨Α₁, hwfM⟩ := (hwf'.bindingsWf _ hmem').read hrM' hD
  have hvalM := hwf'.allLive_read_hctx
    (EnvRead.base (π := ⟨i, Q ++ .loan :: (Z ++ .loan :: R₀)⟩) hl' hrM')
  /- it passes no folded value -/
  have hvQ' : out.VisibleAlong Q :=
    (Write.visibleAlong_iff hwQ _ (fun e S h => by
      have := congrArg List.length h
      simp at this)).mpr hvQ
  have hnf : NoFoldAlong_m625A out (Q ++ .loan :: (Z ++ .loan :: R₀)) :=
    noFold_append_m625A (noFold_of_visible_m625A hvQ') hwQ.readback
      (noFold_cons_m625A (fun _ _ _ _ _ _ _ _ he => by cases he) hca
        (noFold_append_m625A (noFold_of_visible_m625A hvZ) hrZ
          (noFold_cons_m625A (fun _ _ _ _ _ _ _ _ he => by cases he) hfv
            (noFold_of_visible_m625A hvR₀))))
  have hnifhc : ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ .loan :: (Z ++ .loan :: R₀)⟩
      α₀ := not_ifhc_of_noFold_m625A (π := ⟨i, Q ++ .loan :: (Z ++ .loan :: R₀)⟩) hget' hnf
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have h := anchW_of_view_m625A hinv'.hiddenWf hvalM.1 hvalM.2.1 hwfM.1
    fun hα b hb => hin (Z ++ .loan :: R₀) ℓ α₀ α τ_p_0 τ_p w₀ hpin hrS hα hnifhc b hb
  rw [hP] at h
  exact h

end M620A
end BorrowCheck.LLBCA

end
