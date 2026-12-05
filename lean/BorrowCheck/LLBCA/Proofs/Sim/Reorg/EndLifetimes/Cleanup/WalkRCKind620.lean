module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkRC614
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CurAnchStepF

/-!
# RC-W as the seventh kind of the post-phase walk (round m620A)

Proof-only (`reports/bc3-wA-m620.md`; design `reports/bc3-wI-m614.md`, `reports/bc3-wC-m616.md`
C1–C4; the run and its end condition `Cleanup/WalkRC614.lean`, round m615A).

* F‴ₕ at the end of the run (`M620A.fvh_end`, the twin of `M614I.fks_end`): inside the realized
  content at a pin path by (R), below a forget blocker by its `Forgettable` premise (typed killed
  at the view, F‴ₕ's form), below a pinned or cyclic mutable borrow the source's borrow, elsewhere
  the source's (the content's BC view kept above).
* the views of the realized content's subjects are not hidden (`M620A.subj_view`, E3: a hidden view
  is `α₀` or in its chain by (HF), hence an existential of a fold on its path hiding the chain).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
namespace M620A

open Classical M614I

variable {D : BC.DeclCtx}

/-- **F‴ₕ at the end of RC-W** (round m620A; the twin of `M614I.fks_end`): after the run at the
    container `X` (at a VISIBLE position `Q` of the current-frame binding `i`, its opaque child `e`),
    every invisible mutable borrow with a hidden unprotected initial lifetime, a view other than it,
    off the folds hiding its chain, is typed in the context killed at its view: inside the realized
    content at a pin path by (R) (`M614I.subj_end`), below a forget blocker by its `Forgettable`
    premise (`M614I.fb_killView`), below a variable payload vacuously, below a pinned or cyclic
    mutable borrow as the source's borrow (exact contents, borrow uniqueness, the positional
    origin); elsewhere as the source's borrow, the content's BC view kept above. -/
theorem fvh_end {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) {i : Nat} {x : String}
    {root out X c c' n : Value} {Q Q₀ R₀ : PathElems} {e : PathElem} {κ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrX : Read root Q X) (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c)
    (hcomp : Comp D X e κ) (hpaQ : root.PinAlong (Q ++ [e]))
    (hwc : Write root (Q ++ [e]) c' out) (hto' : c'.toBC = κ) (hsat : Sat D c')
    (h0 : Carry0 D Δ Γ Ω (Ω.update i out)) (hmc : MbChain root out)
    (hpmb' : Env.PmbAnchorsHidden Γ (Ω.update i out))
    (hQ₀ : Q = Q₀ ++ R₀) (hrn : Read root Q₀ n)
    (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  obtain ⟨hReorg, hinv', htoBC, hh, ha, hvar, hpre, hof, hpm, hφ⟩ := h0
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hinv'.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := bindings_update_self hget
  have hmem' : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget'
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha]
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  obtain ⟨hcomp', hpc', -, htoX, hnmb⟩ := Comp.set_self (c' := c') hpc hcomp
  have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
  have hwE : EnvWrite Ω ⟨i, Q⟩ (X.setChildTuD e c') (Ω.update i out) := .base hl hwQ rfl
  have hwE2 : EnvWrite Ω ⟨i, Q ++ [e]⟩ c' (Ω.update i out) := .base hl hwc rfl
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hwE hh ha
  /- a borrow off the write -/
  have hdisj : ∀ {p : Path} {nv : Value}, EnvWrite Ω p nv (Ω.update i out) →
      ∀ {q : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
        {w' : Value}, Path.Disjoint p q → EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath q → α₀ ∈ Ω.hidden.toFinset → α₀ ∉ Env.prot Γ Ω → a ≠ α₀ →
      ¬ (Ω.update i out).InsideFoldedHidingChain q α₀ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p := by
    intro p nv hw q ℓ α₀ a τ_p_0 τ_p w' hd hrE hnv hh₀ hnp₀ hne hex
    have hq : ∀ (e : PathElem) (S : PathElems), q ≠ p ++ (e :: S) :=
      fun e S hq => hd.1 (by subst hq; exact ⟨rfl, List.prefix_append _ _⟩)
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    exact hfv q ℓ α₀ a τ_p_0 τ_p w' hrE hnv₀ hh₀ hnp₀ hne hex₀
  intro q ℓ α₀ a τ_p_0 τ_p w' hx hnv hh' hnp hne hex
  rw [hK]
  have hh₀ : α₀ ∈ Ω.hidden.toFinset := by rwa [hh] at hh'
  have hnp₀ : α₀ ∉ Env.prot Γ Ω := by rwa [hP'] at hnp
  rcases EnvWrite.read_cases hwE hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne', old, hold, hwo⟩
  · exact hdisj hwE hd hrE hnv hh₀ hnp₀ hne hex
  · cases S with
    | nil => exact absurd (Read.det hS (.base rfl rfl)).symm (hnmb _ _ _ _ _ _)
    | cons e₁ S₁ =>
    obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hS
    by_cases he : e₁ = e
    · subst e₁
      rw [Value.childAt_setChildTuD_self hcX] at hd
      cases hd
      have hα' : α₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) :=
        Finset.mem_sdiff.mpr ⟨hh', hnp⟩
      have hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω := Finset.mem_sdiff.mpr ⟨hh₀, hnp₀⟩
      have hcc' : (X.setChildTuD e c').childAt e = some c' := Value.pinChildAt_childAt hpc'
      have hrM : Read out (Q ++ e :: S₁) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') :=
        hwQ.readback.append (Read.cons_iff.mpr ⟨c', hcc', hdS⟩)
      /- a fold of the target on the borrow's path hiding a lifetime of its chain makes it exempt -/
      have hifhc : ∀ b, (b = α₀ ∨ b ∈ Env.chain Ω α₀) →
          out.InsideFoldedHidingAlong (Q ++ e :: S₁) b → False := by
        rintro b hb ⟨Qa, ea, Sa, Ta, na, αa, τsa, υa, ηa, ζa, φa, hPa, hra, hηa⟩
        refine hex ⟨⟨i, Qa⟩, ea, Sa, Ta, na, αa, τsa, υa, ηa, ζa, φa, rfl, hPa,
          .base (by simp [Env.lookup, hget']) hra, ?_⟩
        rcases hb with rfl | hb
        · exact .inl hηa
        · exact .inr ⟨b, hηa, by rw [← hch α₀]; exact hb⟩
      /- below a forget blocker of the target -/
      have hfb : out.ForgetBlockedAlong (Q ++ e :: S₁) →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p := by
        rintro ⟨Qf, ef, Rf, uf, hPf, huf, hbf⟩
        rw [hPf] at hrM
        obtain ⟨uf', huf', hrest⟩ := Read.split hrM
        cases Read.det huf' huf
        obtain ⟨cf, hcf, hRf⟩ := Read.cons_iff.mp hrest
        have h := fb_killView hinv' hpmb' hget' huf hcf (.inl hbf) hRf hα'
        rw [hK] at h
        exact h
      /- below a pinned or a cyclic mutable borrow: the source's borrow, kept -/
      have hfrozen : ∀ Ps : PathElems, Read root Ps (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
          ¬ root.PinW (fun η => η = α₀ ∨ η ∈ Env.chain Ω α₀) Ps → ¬ Ω.VisiblePath ⟨i, Ps⟩ →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p := by
        intro Ps hPs hnpw hinvis
        rcases (hmc.1 (fun η => η = α₀ ∨ η ∈ Env.chain Ω α₀)).1 (Q ++ e :: S₁)
            ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ w' hrM rfl with
          ⟨P, w, hr, hw, hH, -, -⟩ | ⟨P, α', τ', w₀, hr, hpw, -⟩ | hF | ⟨b, hb, hhid⟩
        · have hP : (⟨i, P⟩ : Path) = ⟨i, Ps⟩ :=
            (hwf.borrowUnique (EnvRead.base hl hPs) (EnvRead.base hl hr) rfl rfl)
          have hPP : P = Ps := congrArg Path.projs hP
          subst hPP
          have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨i, P⟩ α₀ := by
            intro hi
            obtain ⟨b, v, hb, Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩ :=
              Env.insideFoldedHidingChain_iff_value.mp hi
            have hb' : Ω.bindings[i]? = some (b, v) := hb
            rw [hget] at hb'
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
            rcases hη with hη | ⟨η, hη, hηc⟩
            · exact hifhc α₀ (.inl rfl) (hH α₀ ⟨Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩)
            · exact hifhc η (.inr hηc) (hH η ⟨Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩)
          have ht := hfv ⟨i, P⟩ ℓ α₀ a τ_p_0 τ_p w (EnvRead.base hl hr) hinvis hh₀ hnp₀ hne hex₀
          have hw' : w.toBC = w'.toBC := hw
          unfold HasType at ht ⊢
          rw [← hw']
          exact ht
        · have hP : (⟨i, P⟩ : Path) = ⟨i, Ps⟩ :=
            (hwf.borrowUnique (EnvRead.base hl hPs) (EnvRead.base hl hr) rfl rfl)
          have hPP : P = Ps := congrArg Path.projs hP
          subst hPP
          exact absurd hpw hnpw
        · exact hfb hF
        · exact (hifhc b hb hhid).elim
      by_cases hpin : c'.PinAlong S₁
      · have hR := subj_end hinv hget hrX hvQ hpc hcomp hpaQ hwc hto' hsat
          ⟨hReorg, hinv', htoBC, hh, ha, hvar, hpre, hof, hpm, hφ⟩ hQ₀ hrn hdg hpin hdS hα' hex
        rw [hK] at hR
        unfold HasType at hR ⊢
        exact BC.Subtype.mono (BC.Ctx.Le.kill_self _ (some a)) hR
      · obtain ⟨P₁, e₂, P₂, u, d, rfl, -, hu, hud, hnp', hdP⟩ := not_pinAlong_split hpin hdS
        have hu' : Read out (Q ++ e :: P₁) u :=
          hwQ.readback.append (Read.cons_iff.mpr ⟨c', hcc', hu⟩)
        rcases nonPin_cases hud hnp' with hb | ⟨name, rfl⟩ |
            ⟨ℓp, αp, βp, a1, a2, a3, rfl, rfl⟩ | ⟨ℓc, Αc, αc, a1, a2, a3, a4, rfl, rfl⟩
        · have h := fb_killView hinv' hpmb' hget' hu' hud hb hdP hα'
          rw [hK] at h
          exact h
        · exact absurd (var_frozen hinv' hget' hu' hdP) (not_frozen hinv'.hiddenWf hα')
        · obtain ⟨Q₀', β₀, β'_c, σ_p, σ_c, w_c, hr₀, -, rfl⟩ := hmc.2.1.read hu'
          refine hfrozen (Q₀' ++ .deref :: P₂)
            (hr₀.append (Read.cons_iff.mpr ⟨w_c, rfl, hdP⟩)) (fun hpw => ?_) ?_
          · exact hpw Q₀' .deref P₂ _ rfl hr₀
              (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])
          · rintro ⟨x', v', hv', hvis⟩
            have hv'' : Ω.bindings[i]? = some (.named x', v') := hv'
            rw [hget] at hv''
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv'')
            exact RC608.not_visible_of_opaque hr₀ rfl hvis
        · obtain ⟨Q₀', β, σ_p_0, σ_p, σ_c_0, σ_c, hr₀⟩ := hmc.2.2.1 hu'
          refine hfrozen (Q₀' ++ .cycle :: P₂)
            (hr₀.append (Read.cons_iff.mpr ⟨d, rfl, hdP⟩)) (fun hpw => ?_) ?_
          · exact hpw Q₀' .cycle P₂ _ rfl hr₀
              (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])
          · rintro ⟨x', v', hv', hvis⟩
            have hv'' : Ω.bindings[i]? = some (.named x', v') := hv'
            rw [hget] at hv''
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv'')
            exact RC608.not_visible_of_opaque hr₀ rfl hvis
    · rcases EnvWrite.read_cases hwE2 hx with ⟨hd2, hrE2⟩ | ⟨S', hS', -⟩ | ⟨S', hπ', hne'', -⟩
      · exact hdisj hwE2 hd2 hrE2 hnv hh₀ hnp₀ hne hex
      · exfalso
        have h1 : Q ++ e₁ :: S₁ = (Q ++ [e]) ++ S' := congrArg Path.projs hS'
        simp only [List.append_assoc, List.singleton_append] at h1
        exact he (List.cons.inj (List.append_cancel_left h1)).1
      · exfalso
        have h1 : (Q ++ [e]).length = (Q ++ e₁ :: S₁ ++ S').length :=
          congrArg (fun π : Path => π.projs.length) hπ'
        rw [List.length_append, List.length_append, List.length_append, List.length_cons,
          List.length_cons, List.length_nil] at h1
        have := List.length_pos_iff.mpr hne''
        omega
  · obtain ⟨w, rfl, hto''⟩ := Env.contentAbove_toBC (EnvRead.base hl hrX) htoX hπ hne' hold hwo
    have hq := Path.not_below_of_prefix_pwc hπ
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hwE q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hwE q hq).mpr hb) hi)
    have ht := hfv q ℓ α₀ a τ_p_0 τ_p w hold hnv₀ hh₀ hnp₀ hne hex₀
    unfold HasType at ht ⊢
    rw [hto'']
    exact ht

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

/-! ### ARB-PIN (m616C's `M616C.arbPin`, ported) -/

/-- An ARB-direct path is revealable. -/
theorem arbDirect_revealable {Ω : Env} {π : Path} (h : Ω.ArbDirectPath_m140D π) :
    Ω.RevealablePath π := by
  obtain ⟨x, root, P₁, P₂, α, τ_p, β, τ_f, v_b, hb, hπ, hP₁, hr₁, hP₂⟩ := h
  refine ⟨x, root, hb, ?_⟩
  rw [hπ, Read.revealableAlong_append hr₁]
  exact ⟨hP₁, hP₂.revealable⟩

/-- **ARB-PIN** (m616C, kernel-checked there in scratch; ported): an ARB-direct current-frame
    subject is a subject of the trigger cover — the twin of `Env.trigSubj_of_trigger_m466B`. -/
theorem arbPin {Γ : BC.LftCtx} {Ω : Env}
    (hcons : ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {W : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain ⟨i, W⟩ α₀)
    (harb : Ω.ArbDirectPath_m140D ⟨i, W⟩) :
    Env.TrigSubj_m466B Γ Ω ⟨i, W⟩ x root ℓ α₀ a τ_p_0 τ_p w := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hrv := arbDirect_revealable harb
  have hpin := hrv.pinnable_of_not_exempt hcons hch
  obtain ⟨x₁, v₁, hb₁, hrev⟩ := hrv
  obtain ⟨x₂, v₂, hb₂, hal⟩ := hpin
  have hb₁' : Ω.bindings[i]? = some (.named x₁, v₁) := hb₁
  have hb₂' : Ω.bindings[i]? = some (.named x₂, v₂) := hb₂
  rw [hb] at hb₁' hb₂'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb₁' hb₂'
  obtain ⟨-, rfl⟩ := hb₁'
  obtain ⟨-, rfl⟩ := hb₂'
  obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hα
  exact ⟨by simp only [Env.OutsideCurFrame]; omega, hb, (EnvRead.root_iff_m380A hl).mp hr,
    hrev.pinAlong_m466B, hal, List.mem_toFinset.mp hh, hnp⟩

/-- The ARB-direct subject has a view: with the walk's pre-wrap FKS an `∅`-viewed one passes (R)
    (m616C's `M616C.arbView`, ported). -/
theorem arbView {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain π α₀)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) : ∃ a, α = some a := by
  cases α with
  | none => exact absurd ((hfks π ℓ α₀ none τ_p_0 τ_p w ⟨hr, hnv, .inl hα, hch⟩).1 rfl) hnt
  | some a => exact ⟨a, rfl⟩

/-! ### The unrestricted trigger cover across RC-W (m616C C4) -/

/-- A visible node above RC-W's container keeps its BC view (`Write.read_fwd_bc_m463B` at the
    container, which has no visible child). -/
theorem visNode_fwd {root out X X' n : Value} {Q Q₀ : PathElems} (hrX : Read root Q X)
    (hw : Write root Q X' out) (hbc : X'.toBC = X.toBC) (hop : ∀ e, X.visibleChildAt e = none)
    (hvis : root.VisibleAlong Q₀) (hrn : Read root Q₀ n) :
    ∃ n', out.VisibleAlong Q₀ ∧ Read out Q₀ n' ∧ n'.toBC = n.toBC := by
  have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS => by
    rw [hQS] at hvis
    obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hrX _).mp hvis
    obtain ⟨c₁, hc₁, -⟩ := Value.visibleAlong_cons.mp hvK
    rw [hop e] at hc₁
    cases hc₁
  obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m463B hw hrX hbc hQ₀ hrn
  exact ⟨n', (hw.visibleAlong_iff Q₀ hQ₀).mpr hvis, hrn', hnn⟩

/-- **RC-W keeps the UNRESTRICTED trigger cover** (round m620A; m614I P6, m616C C4 [A] made
    kernel-checked): a subject of the realized content passes (R) (the step's conjunct); a subject
    below another child of `X` is `X`'s; a subject elsewhere is the source's (its content of the same
    BC view, its pin and pinnable paths carried back across the write); the visible nodes keep their
    BC views (G_vis and R_vis carried forward). -/
theorem trigCovAll_rcw {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.TrigCovAll_m620A D Δ Γ Ω) (hs : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    Env.TrigCovAll_m620A D Δ Γ Ω' := by
  obtain ⟨i, x₀, root, out, X, c, c', Q, e₀, hget, -, -, hrX, hpc, hop, hop', -, hwc, hbc, hh, ha,
    hin, rfl⟩ := hs.walkData
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  have hcX : X.childAt e₀ = some c := Value.pinChildAt_childAt hpc
  have hw : Write root Q (X.setChildTuD e₀ c') out := Write.liftChild_m620A hrX hcX hwc
  have hrc : Read root (Q ++ [e₀]) c := hrX.append (Read.cons_iff.mpr ⟨c, hcX, .base rfl rfl⟩)
  have hK'mb : ∀ ℓ α₀ α τ_p_0 τ_p w, X.setChildTuD e₀ c' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop' .deref
    rw [he] at h0
    cases h0
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs'
  obtain ⟨hcur, hget', hrr, hpa, hal, hα₀, hα₀p⟩ := hs'
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  have hgetU := hget'
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    by_cases hin' : ∃ S, π.projs = Q ++ e₀ :: S
    · /- in the realized content: (R) -/
      obtain ⟨S, hS⟩ := hin'
      have hrc' : Read out (Q ++ [e₀]) c' := hwc.readback
      have hS' : π.projs = (Q ++ [e₀]) ++ S := by rw [hS]; simp
      have hnh : ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e₀ :: S⟩ α₀ := by
        have := Value.PinnableAlong.not_ifhc_m437A (π := π) hgetU hal
        obtain ⟨p, P⟩ := π
        simp only at hπi hS
        subst hπi hS
        exact this
      rw [hS'] at hrr hpa
      obtain ⟨m, hm, hmS⟩ := Read.split hrr
      obtain rfl := Read.det hm hrc'
      exact .inl (hin S ℓ α₀ (some α) τ_p_0 τ_p w' (hpa.append_left hrc') hmS
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩) hnh).2
    have hS2 : ∀ U, π.projs ≠ (Q ++ [e₀]) ++ U := fun U hU => hin' ⟨U, by rw [hU]; simp⟩
    rw [hP] at hα₀p
    rw [hhid α₀] at hα₀
    rw [hch] at hal
    have hpa₀ : root.PinAlong π.projs := hwc.pinAlong_back hpa hS2
    have hal₀ := Write.pinnable_nonext_back_m463B hwc hrc hS2 hal
    /- the subject in the source, with a content of the same BC view -/
    obtain ⟨w, hm₀, hww⟩ : ∃ w, Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧
        w'.toBC = w.toBC := by
      by_cases hext : ∃ U, π.projs = Q ++ U
      · obtain ⟨U, hU⟩ := hext
        rw [hU] at hrr
        obtain ⟨m, hm, hmU⟩ := Read.split hrr
        obtain rfl := Read.det hm hw.readback
        cases U with
        | nil => exact absurd (Read.det (.base rfl rfl) hmU) (hK'mb _ _ _ _ _ _)
        | cons f U' =>
            have hfe : f ≠ e₀ := fun hfe => hin' ⟨U', by rw [hU, hfe]⟩
            obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
            rw [Value.childAt_setChildTuD_ne hcX hfe] at hd
            exact ⟨w', by rw [hU]; exact hrX.append (Read.cons_iff.mpr ⟨d, hd, hdU⟩), rfl⟩
      · have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
        obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hrX hS hrr
        obtain ⟨w, rfl, hwrel⟩ := Value.WrapRel.mutBorrow_back (nt := X.setChildTuD e₀ c')
          (v_a := X) (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
        exact ⟨w, hm₀, hwrel.toBC_eq hbc⟩
    rw [hK]
    rcases h π x₀ root ℓ α₀ α τ_p_0 τ_p w ⟨hcur', hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p⟩ with hR |
      ⟨⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩, ⟨Q₁, R₁, n₁, hPQ₁, hvis₁, hrn₁, hrg⟩⟩
    · exact .inl (HasType.toBC_eq_m471B hww hR)
    · obtain ⟨n', hvis', hrn', hnn⟩ := visNode_fwd hrX hw hbc hop hvis hrn
      obtain ⟨n₁', hvis₁', hrn₁', hnn₁⟩ := visNode_fwd hrX hw hbc hop hvis₁ hrn₁
      exact .inr ⟨⟨Q₀, R₀, n', hPQ, hvis', hrn', hnn ▸ hdg⟩, ⟨Q₁, R₁, n₁', hPQ₁, hvis₁', hrn₁',
        hnn₁ ▸ hrg⟩⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    rw [hK]
    rw [hP] at hα₀p
    rw [hhid α₀] at hα₀
    rw [hch] at hal
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w' ⟨hcur', hget', hrr, hpa, hal, hα₀, hα₀p⟩

/-! ### RC-W as the seventh kind, at a covered failing subject (round m620A) -/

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

/-- **RC-W as a walk step of the seventh kind** (round m620A): at a walk state (`SimInvariantCore`,
    the pre-wrap FKS, the rest of the End-exit kit), at a covered failing subject of the trigger
    cover, either the subject lies in the content of a VISIBLE activated reserved loan (the class
    where the run need not keep the current frame's anchor form, `reports/bc3-wA-m620.md` cp. 1), or
    RC-W is a step `Env.PostWalkStepRC_m620A` lowering the measure `M614I.B` and keeping the kit's
    rest. -/
theorem rcw_kind {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hkr : Env.ExitKitRest D Δ Γ Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    {Q₀ R₀ : PathElems} {n : Value} (hW : π.projs = Q₀ ++ R₀) (hvQ₀ : root.VisibleAlong Q₀)
    (hrn : Read root Q₀ n) (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    (∃ (Q : PathElems) (a' : Option Lifetime) (τ_p' τ_c' : BC.Ty) (β : Option Lifetime)
        (τ_f : BC.Ty) (d : Value) (S : PathElems), root.VisibleAlong Q ∧
        Read root Q (.activatedResLoan a' τ_p' τ_c' β τ_f d) ∧ π.projs = Q ++ .loan :: S) ∨
      ∃ Ω', Env.PostWalkStepRC_m620A D Δ Γ Ω Ω' ∧ B D Δ Γ Ω' < B D Δ Γ Ω ∧
        Env.ExitKitRest D Δ Γ Ω' := by
  obtain ⟨Q, e, P, X, c, hP, hrX, hpc, -, -, hvQ, hpaQ, ⟨R₀', hR₀'⟩, out, c', κ, hwc, hcomp, hto',
    hsat, hcarry, hpmb', h0, hmc, hpass⟩ :=
    rcw_at_trigger hinv hfks hkr.pmbAnchorsHidden hs hnt hW hvQ₀ hrn hdg
  have hget : Ω.bindings[π.pos]? = some (.named x, root) := hs.2.1
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    have := hs.1
    unfold Env.OutsideCurFrame at this
    omega
  by_cases harl : ∃ a' τ_p' τ_c' β τ_f d, X = .activatedResLoan a' τ_p' τ_c' β τ_f d
  · /- the blocked class: the container is a visible activated reserved loan -/
    obtain ⟨a', τ_p', τ_c', β, τ_f, d, rfl⟩ := harl
    have he : e = .loan := by
      rcases hcomp with ⟨-, he⟩ | ⟨T, n', αs, θ, τs, vs, ηs, ζ, φ, k, T_d, hX, -⟩
      · exact he
      · cases hX
    subst he
    exact .inl ⟨Q, a', τ_p', τ_c', β, τ_f, d, P, hvQ, hrX, hP⟩
  have hnarl : ∀ a' τ_p' τ_c' β τ_f d, X ≠ .activatedResLoan a' τ_p' τ_c' β τ_f d :=
    fun a' τ_p' τ_c' β τ_f d he => harl ⟨a', τ_p', τ_c', β, τ_f, d, he⟩
  refine .inr ⟨Ω.update π.pos out, ?_, ?_, ?_⟩
  · obtain ⟨hop, hop'⟩ := Comp.noVis hcomp c'
    obtain ⟨-, -, -, htoX, -⟩ := Comp.set_self (c' := c') hpc hcomp
    have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
    have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
    refine ⟨π.pos, x, root, out, X, c, c', Q, e, hget, hcur, hvQ, hrX, hpc, hop, hop', hpaQ, hwc,
      htoX, hcarry, fun hk => ⟨h0.2.2.2.2.2.2.2.2.1 hk.pmbAnchorsHidden,
        h0.2.2.2.2.2.2.2.2.2 hk.phiFoldExists⟩,
      fun hfv => fvh_end hinv hfv hget hrX hvQ hpc hcomp hpaQ hwc hto' hsat h0 hmc hpmb' hR₀' hrn
        hdg,
      hmc.2.2.2,
      fun S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex =>
        ⟨subj_view hinv hget hrX hvQ hpc hcomp hwc hto' hsat h0 hpin hrS hβ hex,
          hpass S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex⟩,
      fun G hA => Value.AnchMBP_m207B.write_leaf_m211B (G := G) hA hwQ hrX hop'
        (Comp.notArl hcomp hnarl c'), rfl⟩
  · have hsub := failSet_rcw hget hrX hpc hcomp hwc h0 hpass
    have hπ : π ∈ FailSet D Δ Γ Ω := ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, hs, hnt⟩
    refine Set.ncard_lt_ncard ?_ (failSet_finite Ω)
    refine ⟨fun π' hπ' => (hsub π' hπ').1, fun hsup => ?_⟩
    exact (hsub π (hsup hπ)).2 ⟨rfl, P, hP⟩
  · exact ⟨h0.2.2.2.2.2.2.2.2.1 hkr.pmbAnchorsHidden, h0.2.2.2.2.2.2.2.2.2 hkr.phiFoldExists⟩

end M620A
end BorrowCheck.LLBCA

end
