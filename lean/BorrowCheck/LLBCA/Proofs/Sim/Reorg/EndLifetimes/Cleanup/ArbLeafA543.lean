module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRaise422
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRes458

/-!
# AR-RAISE with a reservation leaf: the producer of `Value.RaiseDR_m385I.arbLeafA` (round m543A)

Design `reports/bc3-wI-m539.md` cp. 2 (m539I's `arbLeafA`), corrected by `reports/bc3-wC-m541.md`
cp. 5 (C2: the raise datum is kind 14's `Env.ActSyncBData_m512A`; C3: the stored current AND future
are re-chosen). Crate HR1′ of `reports/bc3-wC-m541.md`: an activated reserved borrow `ARB(a, τ_p, β,
τ_f, c)` in the field `k` of a fold, BC-invisible, whose stored current still names a lifetime hidden
afterwards; the walk runs BEFORE the End exit, so the exit's ActLOWER-B (kind 14) cannot re-type it
first. The step the walk writes is ONE RAISE-DR step: the fold's header kept (`step`), the ARB's
stored types re-chosen and a live reservation `C` of its content replaced by a reservation leaf
(`arbLeafA`).

* `Value.ArbLeafAData_m543A`: the BC-level data of the reservation leaf at the node's index —
  WRAP-V-RES (`ρ` live, the self-typing `C ≤ τ_N` in `kill ρ`, `C`'s view forgettable inside) or
  DEMOTE ((D2): the current below the promise and forgettable inside, at `∅`), the twins of
  `Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B` / `.of_demote_m458B`;
* `Value.ArbLeafAData_m543A.leaf`: the leaf's LLBCα facts (subtyping at every loan set, well
  formed, valid) from its data;
* `Env.ArbLeafAData_m543A`: the producer's data at a current-frame binding — kind 14's datum at the
  fold field, the reservation `C` at a loan spine of the ARB's content holding an open borrow, the
  leaf data, the new content re-checked against the RE-CHOSEN stored type, and no gate-selected
  borrow crossed;
* `Env.PostWalkStepRD_m385I.of_arbLeafA_m543A`: the data give a RAISE-DR step (`step` over
  `arbLeafA`; the template is `Env.PostWalkStepRD_m385I.of_arbField_m428B`).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m543A): **the BC-level data of a reservation leaf** written in place of the
    live reservation `C` (index `ΑC`): WRAP-V-RES `VML(ρ, ρ, C, τ_N, [])` from `ρ` live, the
    self-typing `C.toBC ≤ τ_N` in `kill ρ` and `C`'s view forgettable inside (at some index), or
    DEMOTE `RL(true) ↦ RL(false)` from (D2) at `∅`. -/
def Value.ArbLeafAData_m543A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (ΑC : BC.LftSet)
    (C d : Value) : Prop :=
  (∃ (ρ : Lifetime) (τ_N : BC.Ty), d = .virtualMutLoan ρ ρ C τ_N [] ∧ C.IsLiveRes ∧
    BC.LftLive Γh ρ ∧ BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) ΑC C.toBC τ_N ∧
    (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' true C.toBC) ∧
    τ_N.WellFormed D Δ.toBC ∧ τ_N.ValidLifetimes Γh) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
    C = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs ∧
    d = .resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs ∧
    BC.Subtype D Δ.toBC Γh ∅ v_c.toBC τ_p ∧ BC.Forgettable D Δ.toBC Γh ∅ true v_c.toBC)

/-- **The LLBCα facts of a reservation leaf from its data** (round m543A; the leaf parts of
    `Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B` and `.of_demote_m458B`): the leaf form, its LLBCα
    subtyping at every loan set (Subtype-VirtualMutableLoan-Right over Refl, or the de-reservation
    `Subtype.dresKept_m339A`), its well-formedness and validity. The LLBCα forgettability of the
    reservation (or of its current) comes from BC (`Forgettable.of_toBC`). -/
theorem Value.ArbLeafAData_m543A.leaf {Δ : TyVarCtx} {Γh : BC.LftCtx} {ΑC : BC.LftSet}
    {C d : Value} (hD : D.WellFormed) (h : Value.ArbLeafAData_m543A D Δ Γh ΑC C d)
    (hwfC : C.WellFormed D Δ Γh ΑC) (halC : C.AllValidLifetimes Γh) (hHL : C.HiddenLive Γh)
    (hanc : C.AnchorsDead Γh) :
    Value.ArbLeafAOf_m543A d C ∧ (∀ Λ, Subtype D Δ Γh ΑC Λ C d) ∧ d.WellFormed D Δ Γh ΑC ∧
      d.AllValidLifetimes Γh := by
  rcases h with ⟨ρ, τ_N, rfl, hlr, hρ, hkill, ⟨Α'', hfb⟩, hτN, hτNal⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl, hsub, hfb⟩
  · have hforg : Forgettable D Δ Γh ΑC true C :=
      Forgettable.of_toBC hD hwfC halC rfl hfb.change_alpha_inside hHL hanc
    refine ⟨.inl ⟨ρ, τ_N, rfl, hlr⟩,
      fun Λ => .virtualMutLoanRight rfl rfl hρ (.refl rfl) hforg hkill trivial, ?_,
      ⟨hρ, hρ, halC, hτNal, fun _ h => by cases h⟩⟩
    unfold Value.WellFormed
    exact ⟨hwfC, .reflOld rfl, hkill, trivial, hforg.change_alpha_inside, hτN,
      fun _ h => by cases h⟩
  · have hwfC₀ := hwfC
    obtain ⟨-, -, -, hvc, -, -, hseq, -⟩ := hwfC₀
    have halC₀ := halC
    obtain ⟨-, -, -, -, halc, -⟩ := halC₀
    have hHLc : v_c.HiddenLive Γh := fun η hη => hHL η (by simpa [Value.hidden] using hη)
    have hancc : v_c.AnchorsDead Γh := by simpa [Value.AnchorsDead] using hanc
    have hfl : Forgettable D Δ Γh ∅ true v_c :=
      (Forgettable.of_toBC hD hvc halc rfl hfb.change_alpha_inside hHLc hancc).change_alpha_inside
    refine ⟨.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩,
      fun Λ => Subtype.dresKept_m339A hseq hfl hsub, hwfC.dresKept_m339A hsub hfl, ?_⟩
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := halC
    exact ⟨h1, by simp [BC.LftValid], h3, h4, h5, h6, h7, h8⟩

/-- Proof-only (round m543A, `reports/bc3-wA-m543.md`; m539I's AR-RAISE + ActLeaf, m541C's C2–C3):
    **the data of AR-RAISE with a reservation leaf at a current-frame binding `i`**: kind 14's datum
    (`Env.ActSyncBData_m512A`: the fold at the folded spine `Q`, the activated reserved borrow
    `ARB(a, τ_p, β, τ_f, c)` at the loan spine `P` of its field `k`, the BC header re-choice
    `(τ_p, τ_f) ↦ (τ'_p, τ'_f)` at the node's index, the new header well formed and valid, the field
    re-check against the fold's field type); the live reservation `C` at a loan spine `Pc` of `c`,
    holding an open mutable borrow; the BC data of its leaf `d` (`Value.ArbLeafAData_m543A`); the
    new content re-checked against the RE-CHOSEN stored type; no gate-selected mutable borrow
    crossed on the field path. -/
def Env.ArbLeafAData_m543A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (hk : k < vs.length) (P : PathElems) (a β : Option Lifetime)
    (τ_p τ_f τ'_p τ'_f : BC.Ty) (c : Value) (Pc : PathElems) (C d : Value),
    Env.ActSyncBData_m512A D Δ Γ Ω root Q k P a β τ_p τ_f τ'_p τ'_f c ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    c.LoanSpineAlong false Pc ∧ Read c Pc C ∧ C.HasOpenMb ∧
    Value.ArbLeafAData_m543A D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) c Pc) C d ∧
    (∀ c', Write c Pc d c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) c'.toBC
        (.mutBorrow β τ'_f τ'_p)) ∧
    ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p'' : BC.Ty) (w : Value), P ++ .loan :: Pc = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p'' w) → ¬ Env.WalkGate D Γ Tr Ω i root Q α₀' α'

/-- Writing two values with the same BC view at the same path gives values with the same BC view. -/
theorem Write.toBC_eq_two_m543A {v v₁ v₂ n₁ n₂ : Value} {P : PathElems} (h₁ : Write v P n₁ v₁)
    (h₂ : Write v P n₂ v₂) (he : n₂.toBC = n₁.toBC) : v₂.toBC = v₁.toBC :=
  Write.toBC_congr (Write.overwrite h₁ h₂) h₁.readback he

/-- **AR-RAISE with a reservation leaf gives a RAISE-DR step** (round m543A): from
    `Env.ArbLeafAData_m543A` at a current-frame binding, the chain `step` (the fold's header kept)
    over `arbLeafA` (the ARB's stored types re-chosen, the reservation leaf written at `Pc`) exists:
    the new content is well formed (`Write.wellFormed_strict` over `Subtype.write_spine`) and
    re-checks against the re-chosen type, the new field re-checks against the fold's field type
    (kind 14's field re-check, the written ARB having the BC view of kind 14's), the new fold is well
    formed (`Value.WellFormed.replaceFoldedField`), and no selected borrow is crossed
    (`Value.WalkCrossTracked` vacuous). The template is `Env.PostWalkStepRD_m385I.of_arbField_m428B`. -/
theorem Env.PostWalkStepRD_m385I.of_arbLeafA_m543A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) (hT : Env.ArbLeafAData_m543A D Δ Γ Tr Ω i root) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f, c, Pc, C, d,
    hsync, hrK, hPc, hrC, hm, hdat, hre, hsel⟩ := hT
  obtain ⟨T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, hk₁, hQ, hrK₁, hP, hru, hhdr, hwT, hvp, hvf, -,
    hfld⟩ := hsync
  cases Read.det hrK hrK₁
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfk := (hwfK.foldedField hk).1
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hPcf := Value.LoanSpineAlong.foldedSpine Pc hPc
  have hwfu := Value.WellFormed.read_at_spine hru hwfk hPf
  have hwfu₀ := hwfu
  obtain ⟨-, hwfc, -⟩ := hwfu₀
  have hwfc' : c.WellFormed D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) := by
    simpa only [Value.alphaAt] using hwfc
  have hru' : Read root (Q ++ .field k :: P) (.activatedResBorrow a τ_p β τ_f c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hru)
  have hrc : Read root ((Q ++ .field k :: P) ++ [.loan]) c := hru'.append Read.arbLoan_m428B
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrc).hidden_subset η hη))
  have hrCr : Read root ((Q ++ .field k :: P) ++ .loan :: Pc) C :=
    hru'.append (Read.cons_iff.mpr ⟨c, rfl, hrC⟩)
  have hbot : PathElem.bot ∉ (Q ++ .field k :: P) ++ .loan :: Pc := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩, hPcf.var_bot_not_mem.2⟩
  have hCwf := Value.WellFormed.read_at_spine hrC hwfc' hPcf
  have halC : C.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrCr
  have hHLC : C.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrCr).hidden_subset η hη))
  have hancC : C.AnchorsDead Γh := Read.anchorsDead_of_binding hc.hiddenWf hmem hrCr hbot
  obtain ⟨hleaf, hsubL, hdwf, hdal⟩ := hdat.leaf hD hCwf halC hHLC hancC
  /- the new content and the new activated reserved borrow -/
  obtain ⟨c', hwPc⟩ := read_write_exists hrC d
  have hsubc : ∀ Λ, c.loanSet ⊆ Λ →
      Subtype D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) Λ c c' := fun Λ hΛ =>
    Subtype.write_spine hD Pc hPc (fun h => absurd h Bool.false_ne_true) hwfc' hrC hwPc hΛ
      fun Λ' _ => hsubL Λ'
  have hwfcn : c'.WellFormed D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) :=
    hwPc.wellFormed_strict hwfc' (hwfc'.subtype (hHL := hHLc) hD (hsubc _ subset_rfl)) hdwf
  have hch : Value.RaiseDR_m385I D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P)
      (.activatedResBorrow a τ_p β τ_f c) (.activatedResBorrow a τ'_p β τ'_f c') (.loan :: Pc) C :=
    .arbLeafA hhdr hvp hvf hwfu hPc hrC hleaf hwPc hsubL hdal ⟨hwT, hwfcn, hre c' hwPc⟩ hm
  /- the new field and the new fold -/
  obtain ⟨f', hwR⟩ := read_write_exists hru (.activatedResBorrow a τ'_p β τ'_f c')
  obtain ⟨f₀, hwR₀⟩ := read_write_exists hru (.activatedResBorrow a τ'_p β τ'_f c)
  have hff : f'.toBC = f₀.toBC := Write.toBC_eq_two_m543A hwR₀ hwR (by simp [Value.toBC])
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ Γh
      (Value.alphaAt Γh ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => absurd h Bool.false_ne_true) hwfk hru hwR hΛ'
      fun Λ'' hΛ'' => hch.subtype hD Λ'' ((Read.loanSet_subset hru).trans (hΛ'.trans hΛ''))
  have hwff' : f'.WellFormed D Δ Γh (Value.alphaAt Γh ∅ root Q) :=
    hwR.wellFormed_strict hwfk (hwfk.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hch.wf.2
  obtain ⟨-, hfield⟩ := hwfK.foldedField hk
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs[k].loanSet) hwfK hk
    (fun T_d hT' hk'' => ⟨.trans (BC.Compat.symm
        (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwfk.weak hD)).2)
        (hfield T_d hT' hk'').1, by rw [hff]; exact hfld f₀ hwR₀ T_d hT' hk''⟩) hwff' hsubf
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  /- no selected crossing on the field path -/
  have hX : Value.WalkCrossTracked D Δ Γh (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: (P ++ .loan :: Pc)) := by
    intro P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p'' w _ hP₁ h₁ _ hS
    cases P₁ with
    | nil => cases Read.det h₁ (.base rfl rfl)
    | cons e P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP₁
        obtain ⟨rfl, hP₁⟩ := hP₁
        obtain ⟨y, hy, hyr⟩ := Read.cons_iff.mp h₁
        simp [Value.childAt, hk] at hy
        subst hy
        exact absurd hS (hsel P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p'' w hP₁ hyr)
  exact ⟨_, Env.PostWalkStepRD_m385I.of_field_m428B hk hX hget hQ hrK hwK hwfK hwfK' hP hru hch hwR
    halK.2.1 hcur⟩

end BorrowCheck.LLBCA

end
