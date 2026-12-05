module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive

/-!
# Step F of plan 7c′: the current frame's anchor form along the exit pass (round m211B)

Part `mb` of the peeled per-root form (`Value.AnchMBP_m207B`), carried on the current frame's
named roots by `Env.CurAnchHard_m205B`, is kept by the leaf-style writes of the exit pass:
* `Value.AnchMB_m207B.write_noCfgG_m211B`: the `mb` half of `Value.AnchStored_m151D.write_noCfgG_m158I`;
* `Value.AnchMBP_m207B.write_leaf_m211B`: the `mb` half of `Value.AnchStoredP_m155I.write_leaf_m158I`
  (no (C1′) premise on the written node);
* `Env.CurAnchHard_m205B.update_m211B`, `.write_leaf_m211B`: the environment-level forms;
* the pins (`Env.curAnchHard_pinStable_m211B`), the terminal WRAP, WRAP-V and WRAP-DR.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Values -/

/-- Part `mb` is monotone in the set. -/
theorem Value.AnchMB_m207B.mono {G G' : Finset Lifetime} {root : Value}
    (h : root.AnchMB_m207B G) (hG : G ⊆ G') : root.AnchMB_m207B G' :=
  fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm =>
    hG (h Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm)

theorem Value.AnchMBP_m207B.mono {G G' : Finset Lifetime} {root : Value}
    (h : root.AnchMBP_m207B G) (hG : G ⊆ G') : root.AnchMBP_m207B G' :=
  Value.AnchMB_m207B.mono h hG

/-- **The `mb` half of `Value.AnchStored_m151D.write_noCfgG_m158I`**: a write of a node with no
    visible child but (at `loan`) the overwritten one, which is no activated reserved loan, no fake
    loan and no mutable borrow, keeps part `mb`. -/
theorem Value.AnchMB_m207B.write_noCfgG_m211B {G : Finset Lifetime} {root out old nt : Value}
    {W : PathElems} (h : root.AnchMB_m207B G) (hr : Read root W old)
    (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    out.AnchMB_m207B G := by
  intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hrQ hR hrM
  obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := Value.anchor_back_noCfg_m154D hr hw hvis harl hvis' hrQ
  rcases hrel with rfl | ⟨Z, -, hwc⟩
  · exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR hrM
  · cases Z with
    | nil =>
        have hc : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
        exact absurd hc (hfml γ v)
    | cons e Z =>
        obtain ⟨v₀, rfl, hwv, -⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
        rcases hwv.read_cases hrM with ⟨hdisj, hr₁⟩ | ⟨S, rfl, hnS⟩ |
          ⟨S, hZS, hSne, m, hm, hwm⟩
        · have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
            ((hwv.visibleAlong_iff R fun e S he => hdisj.left ⟨e :: S, he.symm⟩).mp
              hR.visibleAlong_m151D) hR.edges_m151D
          exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR₀ hr₁
        · cases S with
          | nil =>
              exact absurd (Read.det (.base rfl rfl) hnS) (hmb ℓ α₀ α τ_p_0 τ_p w)
          | cons e' S =>
              have hvz := (Read.visibleAlong_append hwv.readback (e' :: S)).mp
                hR.visibleAlong_m151D
              obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvz.right
              have he' := (hvis e' c' hc').left
              rcases hR.edges_m151D e' (List.mem_append_right Z List.mem_cons_self) with
                h1 | ⟨i, h1⟩
              · rw [he'] at h1
                cases h1
              · rw [he'] at h1
                cases h1
        · cases S with
          | nil => exact absurd rfl hSne
          | cons e' S =>
              obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwm
              have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
                ((hwv.visibleAlong_iff R fun e'' S'' he => by
                  have := congrArg List.length he
                  rw [hZS] at this
                  simp at this).mp hR.visibleAlong_m151D) hR.edges_m151D
              exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hv₀ hr₀ hR₀ hm

/-- **A leaf write keeps the peeled part `mb`** (the `mb` half of
    `Value.AnchStoredP_m155I.write_leaf_m158I`; no (C1′) premise on the written node). -/
theorem Value.AnchMBP_m207B.write_leaf_m211B {G : Finset Lifetime}
    {root out old nt : Value} {W : PathElems} (h : root.AnchMBP_m207B G)
    (hw : Write root W nt out) (hr : Read root W old)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c) :
    out.AnchMBP_m207B G := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  have hv' := Value.leaf_peelW_vis_m160A hv
  obtain ⟨hsl, hite⟩ := Value.leaf_not_wrapper_m160A hv
  obtain ⟨harl', -, -, -⟩ := Value.head_peelW_m160A hsl hite
  unfold Value.AnchMBP_m207B at h ⊢
  refine h.write_noCfgG_m211B (hr' old hr) hw' (fun e c hc => ?_) (harl' harl)
    (fun γ v he => ?_) (fun ℓ α₀ α τ_p_0 τ_p w he => ?_)
  · rw [hv' e] at hc
    cases hc
  · have := hv' .loan
    rw [he] at this
    simp [Value.visibleChildAt] at this
  · have := hv' .deref
    rw [he] at this
    simp [Value.visibleChildAt] at this

/-! ### Environments -/

/-- **An update of one binding keeps the current frame's form** when the protected set does not
    shrink and the new value of a named current-frame root keeps the form of the old one. -/
theorem Env.CurAnchHard_m205B.update_m211B {Γ : BC.LftCtx} {E : String → Prop} {Ω : Env}
    {i : Nat} {out : Value} (h : Env.CurAnchHard_m205B Γ E Ω)
    (hprot : Env.prot Γ Ω ⊆ Env.prot Γ (Ω.update i out))
    (hstep : ∀ x root, Ω.curFrame.bindings[i]? = some (.named x, root) →
      root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) → out.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω)) :
    Env.CurAnchHard_m205B Γ E (Ω.update i out) := by
  have hG : Γ.live ∪ Env.prot Γ Ω ⊆ Γ.live ∪ Env.prot Γ (Ω.update i out) :=
    Finset.union_subset_union (Finset.Subset.refl _) hprot
  intro x root hm hE
  cases hget : Ω.curFrame.bindings[i]? with
  | none =>
      rw [Env.curFrame_bindings_update_of_none Ω i out hget] at hm
      exact (h x root hm hE).mono hG
  | some p =>
      obtain ⟨b, w⟩ := p
      rw [Env.curFrame_bindings_update Ω i out hget] at hm
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hm
      by_cases hji : i = j
      · subst hji
        rw [List.getElem_set_self] at hjv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjv
        have hw : (BC.Binder.named x, w) ∈ Ω.curFrame.bindings := List.mem_of_getElem? hget
        exact (hstep x w hget (h x w hw hE)).mono hG
      · rw [List.getElem_set_ne hji] at hjv
        have hm₀ : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings := by
          rw [← hjv]
          exact List.getElem_mem _
        exact (h x root hm₀ hE).mono hG

/-- **A leaf write keeps the current frame's form** (no visible child, no activated reserved
    loan), when it keeps the anchor pairs. -/
theorem Env.CurAnchHard_m205B.write_leaf_m211B {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} {π : Path} {old nt : Value} (h : Env.CurAnchHard_m205B Γ E Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.CurAnchHard_m205B Γ E Ω' := by
  obtain ⟨hl, hW, rfl⟩ := hw
  cases hr with
  | base hl₀ hR =>
      rw [hl] at hl₀
      cases hl₀
      refine h.update_m211B (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
        fun x root hget hroot => ?_
      have hl' : Ω.lookup π.pos = some root := by
        have hlt : π.pos < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
        rw [Env.curFrame_bindings_getElem? hlt] at hget
        simp [Env.lookup, hget]
      rw [hl] at hl'
      cases hl'
      exact hroot.write_leaf_m211B hW hR hv harl

/-! ### The pins and the terminal wraps of the exit pass -/

/-- **The pins of policy P keep the current frame's form** (field `pin` of
    `Env.CurAnchPassStable_m207B`): a pinned borrow is a leaf, and the pin keeps the anchor
    pairs. -/
theorem Env.curAnchHard_pinStable_m211B (Γ : BC.LftCtx) (E : String → Prop) :
    Env.PinStable Γ (Env.CurAnchHard_m205B Γ E) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hm _ hw h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  exact h.write_leaf_m211B hr hw
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he) (hw.anchors_iff_of_folds hr (by simp [Value.folds]))

/-- **The terminal WRAP keeps the current frame's form** (field `wrap`): a write of
    `⊥(some c)`. -/
theorem Env.ExitWrapStep.curAnchHard_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env} (hs : Env.ExitWrapStep D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.CurAnchHard_m205B Γ E Ω) : Env.CurAnchHard_m205B Γ E Ω₁ := by
  obtain ⟨-, -, -, -, -, -, ha, -, -, π, x, root, c, τ_b, Α, -, hr, hw, -⟩ :=
    hs.facts hinv.toCore hpre
  exact h.write_leaf_m211B hr hw
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun p => by rw [ha])

/-- **WRAP-V keeps the current frame's form** (field `wrapV`): a write of a virtual mutable loan,
    whose child is not visible. -/
theorem Env.ExitWrapVStep.curAnchHard_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env} (hs : Env.ExitWrapVStep D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (h : Env.CurAnchHard_m205B Γ E Ω) : Env.CurAnchHard_m205B Γ E Ω₁ := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨-, -, -, -, -, -, -, ha⟩ :=
    hs.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  rcases hs with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hst, hc, -,
    -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ | hs
  · obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hst hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll) (.base hl hwAll rfl)
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
      (fun _ _ _ _ _ _ he => by cases he) (fun p => by rw [ha])
  · /- round m350B: the fold-field arm -/
    obtain ⟨i, x, root, out, W, N, ρ, τ_N, -, hget, hrAll, hwAll, rfl⟩ := hs.envWrite
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, W⟩) (.base hl hrAll) (.base hl hwAll rfl)
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
      (fun _ _ _ _ _ _ he => by cases he) (fun p => by rw [ha])

/-- A dead wrap is a leaf, not an activated reserved loan. -/
theorem Value.DeadWrapOf.leaf_m211B {d n : Value} (hd : d.DeadWrapOf n) :
    (∀ e, d.visibleChildAt e = none) ∧
      ∀ a τ_p₁ τ_c₁ β τ_f c, d ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨fun e => by simp [Value.visibleChildAt], fun _ _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun e => by simp [Value.visibleChildAt], fun _ _ _ _ _ _ he => by cases he⟩

/-- **WRAP-DR keeps the current frame's form** (field `wrapDR`): a write of a dead borrow
    retaining the node. -/
theorem Env.ExitWrapDRStepG.curAnchHard_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env} (hs : Env.ExitWrapDRStepG D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (h : Env.CurAnchHard_m205B Γ E Ω) : Env.CurAnchHard_m205B Γ E Ω₁ := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨-, -, -, -, -, -, -, ha⟩ :=
    hs.1.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  have hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  rcases hs.1 with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hst, hc, -, -,
      hrM, hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, -, hrK, hwK,
      -, -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hst hc hrM hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll) (.base hl hwAll rfl)
      hdw.leaf_m211B.1 hdw.leaf_m211B.2 hanc
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
    have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) d
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      .fieldAdt rfl hget' rfl rfl hwP
    have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) m :=
      .fieldAdt rfl hget' rfl hrM
    exact h.write_leaf_m211B (π := ⟨i, Q ++ .field k :: P⟩) (.base hl (hrK.append hrK₁))
      (.base hl (Write.append hrK hwK₁ hwK) rfl) hdw.leaf_m211B.1 hdw.leaf_m211B.2 hanc

/-! ### The LOWER/NORM cascade -/

/-- **The `mb` half of `Value.AnchStored_m151D.of_skel_m166A`**: part `mb` only reads the
    skeleton. -/
theorem Value.AnchMB_m207B.of_skel_m211B {G : Finset Lifetime} {x y : Value}
    (h : x.AnchMB_m207B G) (he : y.skel_m166A = x.skel_m166A) : y.AnchMB_m207B G := by
  intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm
  have hvis' : x.VisibleAlong Q := Value.VisibleAlong.of_skel_m166A he hvis
  obtain ⟨u, hu, hue⟩ := Read.of_skel_m166A he hr
  obtain ⟨τ_p₀, τ_c₀, τ_f₀, c₀, rfl, hc⟩ := Value.eq_arl_of_skel_m166A hue
  obtain ⟨v₀, rfl, hv⟩ := Value.eq_fml_of_skel_m166A hc
  obtain ⟨n, hn, hne⟩ := Read.of_skel_m166A hv.symm hm
  obtain ⟨α', τ_p_0', τ_p', w', rfl⟩ := Value.eq_mb_of_skel_m166A hne
  exact h Q a τ_p₀ τ_c₀ β τ_f₀ γ v₀ R ℓ α₀ α' τ_p_0' τ_p' w' hvis' hu
    (Value.StructAlong.of_skel_m166A hv.symm hR) hn

/-- **The same-shape mutable borrow class keeps the peeled part `mb`** (the `mb` half of
    `Value.AnchStep_m155I.mbView_m166A`). -/
theorem Value.AnchMBP_m207B.mbView_m211B {G : Finset Lifetime} {root out : Value}
    {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ_p τ_p_0' τ_p' : BC.Ty} {w : Value} (h : root.AnchMBP_m207B G)
    (hr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root W (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w) out) : out.AnchMBP_m207B G := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  unfold Value.AnchMBP_m207B at h ⊢
  exact h.of_skel_m211B (Write.skel_eq_m166A hw' (hr' _ hr)
    (by simp only [Value.peelW_m155I, Value.skel_m166A]))

/-- **ActHIDE keeps the peeled part `mb`** (round m356B: the peel removes shared loans, so the
    skeleton is kept). -/
theorem Value.AnchMBP_m207B.shrHide_m356B {G : Finset Lifetime} {root out : Value}
    {W : PathElems} {ℓ : LoanId} {γ : Option Lifetime} {w : Value} (h : root.AnchMBP_m207B G)
    (hr : Read root W (.shrLoan true ℓ γ w))
    (hw : Write root W (.shrLoan false ℓ γ w) out) : out.AnchMBP_m207B G := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  unfold Value.AnchMBP_m207B at h ⊢
  exact h.of_skel_m211B (Write.skel_eq_m166A hw' (hr' _ hr) (by simp only [Value.peelW_m155I]))

/-- **SYNC-A keeps the peeled part `mb`** (round m424A: the skeleton forgets an activated
    reserved loan's types). -/
theorem Value.AnchMBP_m207B.arlFuture_m424A {G : Finset Lifetime} {root out : Value}
    {W : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f τ'_f : BC.Ty} {c : Value}
    (h : root.AnchMBP_m207B G) (hr : Read root W (.activatedResLoan a τ_p τ_c β τ_f c))
    (hw : Write root W (.activatedResLoan a τ_p τ_c β τ'_f c) out) : out.AnchMBP_m207B G := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  unfold Value.AnchMBP_m207B at h ⊢
  exact h.of_skel_m211B (Write.skel_eq_m166A hw' (hr' _ hr)
    (by simp only [Value.peelW_m155I, Value.skel_m166A]))

/-- A folded value has no visible child and is no activated reserved loan. -/
theorem Value.adt_folded_leaf_m211B {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    (∀ e, (Value.adt T n false h τs vs ηs ζ φ).visibleChildAt e = none) ∧
      ∀ a τ_p₁ τ_c₁ β τ_f c,
        Value.adt T n false h τs vs ηs ζ φ ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c :=
  ⟨fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt],
    fun _ _ _ _ _ _ he => by cases he⟩

/-! ### Round m477A: the current frame's form across ActNUNFOLD (`Env.ActNestedUnfoldStep_m477A`) -/

/-- `Value.anchor_back_noCfg_m154D` with the activated-reserved-loan exclusion asked only of the
    read node's content (round m477A): a written node that is an activated reserved loan, but not
    with the content `c` of the configuration read in the target, is allowed. -/
theorem Value.anchor_back_noCfgF_m477A {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} (harl : nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hvis' : out.VisibleAlong Q)
    (hrQ : Read out Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    ∃ Q₀ c₀, root.VisibleAlong Q₀ ∧ Read root Q₀ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∧
      (c₀ = c ∨ ∃ Z, W = Q₀ ++ .loan :: Z ∧ Write c₀ Z nt c) := by
  rcases hw.read_cases hrQ with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hnS⟩ | ⟨S, hWS, hSne, old', hold', hwo⟩
  · exact ⟨Q, c, (hw.visibleAlong_iff Q fun e S he => hdisj.1 ⟨e :: S, he.symm⟩).mp hvis',
      hr₀, .inl rfl⟩
  · cases S with
    | nil => exact absurd (Read.det (.base rfl rfl) hnS) harl
    | cons e T =>
        obtain ⟨hvW, hvS⟩ := (Read.visibleAlong_append hw.readback (e :: T)).mp hvis'
        obtain ⟨c', hc', hcv⟩ := Value.visibleAlong_cons.mp hvS
        obtain ⟨he, hco⟩ := hvis e c' hc'
        obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hnS
        have hdc : d = c' :=
          Option.some.inj (hd.symm.trans (Value.childAt_of_visibleChildAt hc'))
        rw [hdc, hco] at hdT
        rw [hco] at hcv
        have hvW₀ : root.VisibleAlong W := (hw.visibleAlong_iff W fun e' S' h' => by
          have := congrArg List.length h'
          simp at this).mp hvW
        exact ⟨W ++ T, c, (Read.visibleAlong_append hr T).mpr ⟨hvW₀, hcv⟩, hr.append hdT,
          .inl rfl⟩
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwo
        refine ⟨Q, c₀, (hw.visibleAlong_iff Q fun e' S' h' => ?_).mp hvis', hold',
          .inr ⟨S, hWS, hwc⟩⟩
        have := congrArg List.length h'
        rw [hWS] at this
        simp at this

/-- `Value.AnchMB_m207B.write_noCfgG_m211B` with the activated-reserved-loan exclusion weakened to
    an activated reserved loan holding a fake mutable loan (round m477A). -/
theorem Value.AnchMB_m207B.write_noCfgGF_m477A {G : Finset Lifetime} {root out old nt : Value}
    {W : PathElems} (h : root.AnchMB_m207B G) (hr : Read root W old)
    (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f γ v, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v))
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    out.AnchMB_m207B G := by
  intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hrQ hR hrM
  obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ :=
    Value.anchor_back_noCfgF_m477A hr hw hvis (harl a τ_p₁ τ_c₁ β τ_f γ v) hvis' hrQ
  rcases hrel with rfl | ⟨Z, -, hwc⟩
  · exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR hrM
  · cases Z with
    | nil =>
        have hc : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
        exact absurd hc (hfml γ v)
    | cons e Z =>
        obtain ⟨v₀, rfl, hwv, -⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
        rcases hwv.read_cases hrM with ⟨hdisj, hr₁⟩ | ⟨S, rfl, hnS⟩ |
          ⟨S, hZS, hSne, m, hm, hwm⟩
        · have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
            ((hwv.visibleAlong_iff R fun e S he => hdisj.left ⟨e :: S, he.symm⟩).mp
              hR.visibleAlong_m151D) hR.edges_m151D
          exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR₀ hr₁
        · cases S with
          | nil =>
              exact absurd (Read.det (.base rfl rfl) hnS) (hmb ℓ α₀ α τ_p_0 τ_p w)
          | cons e' S =>
              have hvz := (Read.visibleAlong_append hwv.readback (e' :: S)).mp
                hR.visibleAlong_m151D
              obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvz.right
              have he' := (hvis e' c' hc').left
              rcases hR.edges_m151D e' (List.mem_append_right Z List.mem_cons_self) with
                h1 | ⟨i, h1⟩
              · rw [he'] at h1
                cases h1
              · rw [he'] at h1
                cases h1
        · cases S with
          | nil => exact absurd rfl hSne
          | cons e' S =>
              obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwm
              have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
                ((hwv.visibleAlong_iff R fun e'' S'' he => by
                  have := congrArg List.length he
                  rw [hZS] at this
                  simp at this).mp hR.visibleAlong_m151D) hR.edges_m151D
              exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hv₀ hr₀ hR₀ hm

/-- **A written value with no fake mutable loan on the written path peels to no fake mutable
    loan** when the written node does not (round m477A): `Value.peelW_m155I` strips shared loans
    and `ite` nodes, which the path enters; any other head is kept. -/
theorem Write.peelW_ne_fml_m477A {c nt c' : Value} {P : PathElems} (hw : Write c P nt c')
    (hnt : ∀ γ v, nt.peelW_m155I ≠ .fakeMutLoan γ v)
    (hnfs : ∀ (S₁ S₂ : PathElems) (γ : Option Lifetime) (v : Value), P = S₁ ++ S₂ →
      ¬ Read c S₁ (.fakeMutLoan γ v)) :
    ∀ γ v, c'.peelW_m155I ≠ .fakeMutLoan γ v := by
  induction hw with
  | base hP hout =>
      subst hout
      exact hnt
  | shrLoan hv hP hout _ ih =>
      subst hv hP hout
      simp only [Value.peelW_m155I]
      exact ih hnt fun S₁ S₂ γ v he hr =>
        hnfs (.loan :: S₁) S₂ γ v (by simp [he]) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | ifThenElse hv hP hout _ ih =>
      subst hv hP hout
      simp only [Value.peelW_m155I]
      exact ih hnt fun S₁ S₂ γ v he hr =>
        hnfs (.ifThenElse :: S₁) S₂ γ v (by simp [he]) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | fakeMutLoan hv hP _ _ _ =>
      subst hv hP
      exact absurd (.base rfl rfl) (hnfs [] _ _ _ rfl)
  | var hv _ hout _ _ | derefBox hv _ hout _ _ | derefMutBorrow hv _ hout _ _
  | cyclicMutBorrow hv _ hout _ _ | pinnedMutBorrow hv _ hout _ _ | virtualMutLoan hv _ hout _ _
  | bot hv _ hout _ _ | deadMutBorrow hv _ hout _ _ | deadShrBorrow hv _ hout _ _
  | activatedResBorrow hv _ hout _ _ | resLoan hv _ hout _ _ | activatedResLoan hv _ hout _ _
  | cyclicResLoan hv _ hout _ _ | fieldTuple hv _ _ hout _ _ | fieldAdt hv _ _ hout _ _ =>
      subst hv hout
      simp [Value.peelW_m155I]

/-- **The peeled part `mb` across ActNUNFOLD** (round m477A): the activated container `u₀` is
    written as a leaf (no visible child); its peeled image is no activated reserved loan holding a
    fake mutable loan, since no fake loan lies on the unfolded node's loan spine
    (`Write.peelW_ne_fml_m477A`). -/
theorem Value.AnchMBP_m207B.actUnfold_m477A {G : Finset Lifetime} {root out u₀ c₀ c₀' : Value}
    {Q S : PathElems} {τ_s : BC.Ty} {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
    (h : root.AnchMBP_m207B G) (hrK : Read root Q u₀) (hwK : Write root Q (u₀.actSet c₀') out)
    (hs : u₀.actStored = some τ_s) (hwP : Write c₀ S (.adt T n true none τs vs [] none false) c₀')
    (hnfs : ∀ (S₁ S₂ : PathElems) (γ : Option Lifetime) (v : Value), S = S₁ ++ S₂ →
      ¬ Read c₀ S₁ (.fakeMutLoan γ v)) :
    out.AnchMBP_m207B G := by
  obtain ⟨W', hw', hr', -⟩ := hwK.peelW_m158I
  have hpf : ∀ γ v, c₀'.peelW_m155I ≠ .fakeMutLoan γ v :=
    Write.peelW_ne_fml_m477A hwP (fun _ _ he => by simp [Value.peelW_m155I] at he) hnfs
  unfold Value.AnchMBP_m207B at h ⊢
  refine h.write_noCfgGF_m477A (hr' u₀ hrK) hw' (fun e c hc => ?_) (fun a τ_p₁ τ_c₁ β τ_f γ v he => ?_)
    (fun γ v he => ?_) (fun ℓ α₀ α τ_p_0 τ_p w he => ?_)
  · cases u₀ with
    | activatedResBorrow => simp [Value.actSet, Value.peelW_m155I, Value.visibleChildAt] at hc
    | activatedResLoan => simp [Value.actSet, Value.peelW_m155I, Value.visibleChildAt] at hc
    | _ => simp [Value.actStored] at hs
  · cases u₀ with
    | activatedResBorrow => simp [Value.actSet, Value.peelW_m155I] at he
    | activatedResLoan =>
        simp only [Value.actSet, Value.peelW_m155I, Value.activatedResLoan.injEq] at he
        exact hpf γ v he.2.2.2.2.2
    | _ => simp [Value.actStored] at hs
  · cases u₀ with
    | activatedResBorrow => simp [Value.actSet, Value.peelW_m155I] at he
    | activatedResLoan => simp [Value.actSet, Value.peelW_m155I] at he
    | _ => simp [Value.actStored] at hs
  · cases u₀ with
    | activatedResBorrow => simp [Value.actSet, Value.peelW_m155I] at he
    | activatedResLoan => simp [Value.actSet, Value.peelW_m155I] at he
    | _ => simp [Value.actStored] at hs

/-- **A step of the live cascade keeps the current frame's form**, when it keeps the anchor
    pairs: LOWER, NORM at depth, ActLOWER and P-DEMOTE write a folded value over a folded value
    (a leaf), ActNORM rewrites a mutable borrow into one of the same shape. -/
theorem Env.ExitCascadeStep.curAnchHard_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env} (hs : Env.ExitCascadeStep D Δ Γ Ω Ω₁)
    (ha : Ω₁.anchors = Ω.anchors) (h : Env.CurAnchHard_m205B Γ E Ω) :
    Env.CurAnchHard_m205B Γ E Ω₁ := by
  have hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := hs
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA writes an activated reserved borrow (no visible child: a leaf) -/
      obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, -, -, -, -, -,
        -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAB.pos
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact h.write_leaf_m211B (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll) (.base hl hwAll rfl)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) hanc
    /- round m512A: ActLOWER-B (a write inside a folded value, a leaf for the form) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAB
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  rotate_right 1
  · /- round m483A: ActNRAISE writes a folded value over a folded value (a leaf) -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, hget, -, -,
      -, -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAR.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll) (.base hl hwAll rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, -, -, -, -, -, -, -, hrAll, hwAll, -,
      rfl⟩ := hAM.pos_m475B
    refine h.update_m211B (Env.prot_congr_perm rfl fun p => (hanc p).symm).subset
      fun x' root' hget' hroot => ?_
    have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget').1
    rw [Env.curFrame_bindings_getElem? hlt, hget] at hget'
    cases hget'
    -- the peel drops the materialized shared loan
    have hpe : out.peelW_m155I = root.peelW_m155I := by
      obtain ⟨W', hw', hr', -⟩ := hwAll.peelW_m158I
      have he : (Value.shrLoan true ℓ ρ c).peelW_m155I = c.peelW_m155I := by
        simp only [Value.peelW_m155I]
      rw [he] at hw'
      exact Write.det hw' (hr' c hrAll).write_self
    unfold Value.AnchMBP_m207B at hroot ⊢
    rw [hpe]
    exact hroot
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hNU
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, -, hrK, hwK, hs,
      -, -, -, -, hwP, -, -, -, hnfs, -, -, rfl⟩ := hAU
    refine h.update_m211B (Env.prot_congr_perm rfl fun p => (hanc p).symm).subset
      fun x' root' hget' hroot => ?_
    have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget').1
    rw [Env.curFrame_bindings_getElem? hlt, hget] at hget'
    cases hget'
    exact hroot.actUnfold_m477A hrK hwK hs hwP hnfs
  rotate_right 3
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      -, -, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll) (.base hl hwAll rfl)
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by cases he) hanc
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, -, -, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    refine h.update_m211B (Env.prot_congr_perm rfl fun p => (hanc p).symm).subset
      fun x' root' hget' hroot => ?_
    have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget').1
    rw [Env.curFrame_bindings_getElem? hlt, hget] at hget'
    cases hget'
    exact hroot.shrHide_m356B hrAll hwAll
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, -, -, -, -, -,
      -, -, hrAll, hwAll, -, -, -, rfl⟩ := hSA.pos
    refine h.update_m211B (Env.prot_congr_perm rfl fun p => (hanc p).symm).subset
      fun x' root' hget' hroot => ?_
    have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget').1
    rw [Env.curFrame_bindings_getElem? hlt, hget] at hget'
    cases hget'
    exact hroot.arlFuture_m424A hrAll hwAll
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -,
      rfl⟩ := hL
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, -, -, -, -, -, rfl⟩ := hN.toF
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hst,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hst hc hrc hwP
    refine h.update_m211B (Env.prot_congr_perm rfl fun p => (hanc p).symm).subset
      fun x' root' hget' hroot => ?_
    have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget').1
    rw [Env.curFrame_bindings_getElem? hlt, hget] at hget'
    cases hget'
    exact hroot.mbView_m211B hrAll hwAll
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, rfl⟩ := hDm.toF
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hNR
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc

/-- **The live cascade keeps the current frame's form** (field `cascade` of
    `Env.CurAnchPassStable_m207B`), along `Env.exitCascade_chain`'s invariants. -/
theorem Env.exitCascade_curAnchHard_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env}
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.CurAnchHard_m205B Γ E Ω) : Env.CurAnchHard_m205B Γ E Ω₁ := by
  induction hch with
  | refl => exact h
  | @tail Ω₂ Ω₃ hch₂ hs ih =>
      obtain ⟨-, hcore, hpre', -⟩ := Env.exitCascade_chain hch₂ hinv hpre
      obtain ⟨-, -, -, -, -, -, ha, -⟩ := Env.ExitCascadeStep.facts hcore hpre' hs
      exact hs.curAnchHard_m211B ha ih

/-- **The steps of a live step of the exit pass keep the current frame's form**
    (`Env.CurAnchPassStable_m207B`, all five fields proved). -/
theorem Env.curAnchPassStable_m211B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (E : String → Prop) : Env.CurAnchPassStable_m207B D Δ Γ E where
  cascade hch hinv hpre _ h := Env.exitCascade_curAnchHard_m211B hch hinv.toCore hpre h
  wrap hs hinv hpre _ h := hs.curAnchHard_m211B hinv hpre h
  wrapV hs hinv _ h := hs.curAnchHard_m211B hinv h
  wrapDR hs hinv _ h := hs.curAnchHard_m211B hinv h
  pin := Env.curAnchHard_pinStable_m211B Γ E

end BorrowCheck.LLBCA
