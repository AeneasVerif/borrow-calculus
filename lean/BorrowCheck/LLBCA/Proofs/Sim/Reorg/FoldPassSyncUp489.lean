module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSync484
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.IndexUp489
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSyncLK494

/-!
# The pass's re-choice data from INDEX-UP (round m489A)

`reports/bc3-wA-m489.md`. Round m484A left, in `fold_pass_residual_open_m398A`, the DATA of the pass's
future re-choice at a stale activated node (`Env.PassSyncFAt_m484A`: the header raise and the
content's re-check at the node's LLBCα index), which the tracked descent supplies only at its own
index (m482I's class-A gap). With INDEX-UP (`Value.indexUp_m489A`) the descent's data off a
target-side shared-loan type node is SYNC's loan-spine data `Env.ActSyncDataLS_m489A`, and that is
the pass's data:

* **`Env.ActSyncDataLS_m489A.passSyncF_m489A`** — the SYNC data on a loan spine of a fold field is
  `Env.PassSyncFAt_m484A` (the re-chosen future `F`, the fold anchor `none`).

So a stale node reached by the congruence with INDEX-UP's first disjunct and a NORM-good image is a
`Env.PassSyncShapeG_m484A` (its first data alternative), excluded from the pass residue by `hnSG`.

* **`Env.ActSyncDataLK_m494A.passSyncF_m494A`** (round m494A, `reports/bc3-wA-m494.md`) — the same
  with a CHOSEN future (`Env.ActSyncDataLK_m494A`: e.g. the loan-keeping future
  `BC.SubtypeTF.loanKeep_m494A` off INDEX-UP's escape): a stale node with such a datum whose future
  is NORM-good is a `Env.PassSyncShapeG_m484A` too.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck

/-- **SYNC's loan-spine data is the pass's SYNC-F data** (round m489A): the header raise and the
    content's re-check at the node's LLBCα index (`Env.syncA_premises_of_up_m482I`, the descent's
    `τ_f ≤ F` moved by INDEX-UP's retarget), the new header well formed and valid, and the field's
    re-check after ANY write of the re-chosen node (the descent's rebuild with the
    Subtype-ReservedLoan congruence). -/
theorem Env.ActSyncDataLS_m489A.passSyncF_m489A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {a : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime}
    {τ_f F : BC.Ty} {c : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hsd : Env.ActSyncDataLS_m489A D Δ Γ Ω root Q (.activatedResLoan a τ_p τ_c β τ_f c) F) :
    Env.PassSyncFAt_m484A D Δ Γ Ω root Q a τ_p τ_c β τ_f F c := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, P', a₁, τ_p₁, τ_c₁, β₁, τ_f₁, c₁, T_d,
    hk', α', Pp, C', β', Α', rfl, hQ₀, hrK, hζ, hP, hrN, heq, hT, hreb, hup, hwfQ, hvQ, hge, hle, hp,
    hc, hf, -⟩ := hsd
  simp only [Value.activatedResLoan.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hnwf := Value.WellFormed.read_at_spine hrN (hwfK.foldedField hk).1
    (Value.LoanSpineAlong.foldedSpine P hP.loanSpine)
  obtain ⟨-, hNty, -, hcty⟩ := hnwf
  obtain ⟨hpc, -, hwp, hwc, -, hcla, hclb⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  obtain ⟨-, hcPF, hwP', -, hwF, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwfQ
  obtain ⟨-, -, -, -, hvF⟩ := BC.Ty.ValidLifetimes_resLoan.mp hvQ
  have hpF : BC.Compat D τ_p F := (hp.toSubtype.wf_compat hD hwP').symm.trans hcPF
  obtain ⟨hhdr, hre⟩ := Env.syncA_premises_of_up_m482I (τ_p := τ_p) (τ_c := τ_c) (a := a) hf hup hcty
  refine ⟨Q₀, P, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, rfl, hQ₀, hrK, hP.loanSpine, hrN, hhdr,
    BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpF, hwp, hwc, hwF, hcla, hclb⟩, hvF, hre, ?_⟩
  intro f' hwP T_d' hT' _
  cases hT.unique hT'
  rw [BC.LftCtx.killOpt_of_dead_m556A hζ]
  exact (hreb _ _ (hP.write_toBC hrN hwP)
    (.resLoan (by simp [Value.toBC]) rfl hge hle hp hc (.refl rfl) hwP')).toSubtype

/-- **SYNC's data with a chosen future is the pass's SYNC-F data** (round m494A; twin of
    `Env.ActSyncDataLS_m489A.passSyncF_m489A`): the header raise and the content's re-check are
    `τ_f ≤ F''` at the node's LLBCα index; the field's re-check after any write of the re-chosen node
    is the descent's rebuild with the Subtype-ReservedLoan congruence, whose future premise is
    `F'' ≤ F` at the descent index. -/
theorem Env.ActSyncDataLK_m494A.passSyncF_m494A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {a : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime}
    {τ_f F'' : BC.Ty} {c : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hsd : Env.ActSyncDataLK_m494A D Δ Γ Ω root Q (.activatedResLoan a τ_p τ_c β τ_f c) F'') :
    Env.PassSyncFAt_m484A D Δ Γ Ω root Q a τ_p τ_c β τ_f F'' c := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, P', a₁, τ_p₁, τ_c₁, β₁, τ_f₁, c₁, T_d,
    hk', α', Pp, C', β', F, Α', rfl, hQ₀, hrK, hζ, hP, hrN, heq, hT, hreb, hwP', hge, hle, hp, hc,
    hFF, hfI, hwF, hvF, -⟩ := hsd
  simp only [Value.activatedResLoan.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hnwf := Value.WellFormed.read_at_spine hrN (hwfK.foldedField hk).1
    (Value.LoanSpineAlong.foldedSpine P hP.loanSpine)
  obtain ⟨-, hNty, -, hcty⟩ := hnwf
  obtain ⟨hpc, hpf, hwp, hwc, hwf_f, hcla, hclb⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  have hpF : BC.Compat D τ_p F'' := hpf.trans (hfI.wf_compat hD hwf_f)
  refine ⟨Q₀, P, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, rfl, hQ₀, hrK, hP.loanSpine, hrN,
    .resLoan rfl rfl .refl .refl .refl .refl hfI,
    BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpF, hwp, hwc, hwF, hcla, hclb⟩, hvF,
    .trans hcty (.mutLoan rfl rfl .refl hfI), ?_⟩
  intro f' hwP T_d' hT' _
  cases hT.unique hT'
  rw [BC.LftCtx.killOpt_of_dead_m556A hζ]
  exact (hreb _ _ (hP.write_toBC hrN hwP)
    (.resLoan (by simp [Value.toBC]) rfl hge hle hp hc hFF hwP')).toSubtype

/-! ### Round m494A: the pass's SYNC-F datum built from the descent -/

/-- Proof-only (round m494A): **the STRUCTURAL shape of the pass's SYNC-F** (the twin of the exit's
    `Env.ExitChainShapeSyncD_m494A`, no datum asked): the subject's path is
    `(Q₀ ++ field k :: P) ++ loan :: (S ++ T)` below the activated reserved loan `u` read at the
    loan-spine path `P` of the field `k` of the unanchored fold read at `Q₀`, `S` a loan-spine
    chain of `u`'s content, `u`'s index NORM-good for the subject's view `a`.
    Round m565B (`reports/bc3-wB-m565.md`, X12-DR / PA5): the `NormIdxOK` clause on the node's index is
    dropped; the walk tries Dead-Right before HID-BELOW-VIEW at its NORM leaf and records the
    stale-index states it cannot dispatch as (L5) / (L6P) of `Env.PassChainLeftLSA_m481A`. -/
def Env.PassSyncShapeD_m494A (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ P S T : PathElems) (Tn : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (P' : BC.PathElems) (a' : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (m : Nat),
    π.projs = (Q₀ ++ .field k :: P) ++ .loan :: (S ++ T) ∧
    Read root Q₀ (.adt Tn n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].SLPathFP P P' ∧ Read vs[k] P (.activatedResLoan a' τ_p τ_c β τ_f c) ∧
    Env.ExitChainLSN_m468A m c S

/-- Proof-only (round m494A): **a NORM-good re-chosen future** for the pass: well formed, valid,
    erase-equal to the stored future, and no lifetime of the new stored type `mut_loan β X`
    NORM-bad for the subject's view `a` (what `Env.PassSyncShapeG_m484A` asks). -/
def Env.PassSyncAdm_m494A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (a : Lifetime) (β : Option Lifetime) (τ_f X : BC.Ty) : Prop :=
  X.WellFormed D Δ.toBC ∧ X.ValidLifetimes (Env.hctx Γ₀ Ω) ∧
    X.eraseLifetimes = τ_f.eraseLifetimes ∧
    ∀ y ∈ (BC.Ty.mutLoan β X).lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)

/-- Proof-only (round m494A): **the leftovers of the pass's SYNC-F built from the descent** (the
    twin of the exit's `Env.SyncLeftD_m494A`, NORM-goodness in place of the view-relative one):
    (J) a node judged above `u`, (NC) `u` reached without Subtype-ReservedLoan congruence data,
    (LK) no NORM-good future between the stored one (at `u`'s LLBCα index) and the image's (at the
    descent index), the image's own future and the loan-keeping one recorded. -/
def Env.PassSyncLeftD_m494A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) (a : Lifetime) : Prop :=
  ∃ (Q₀ P S T : PathElems) (Tn : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (P' : BC.PathElems) (a' : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
    π.projs = (Q₀ ++ .field k :: P) ++ .loan :: (S ++ T) ∧
    Read root Q₀ (.adt Tn n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].SLPathFP P P' ∧ Read vs[k] P (.activatedResLoan a' τ_p τ_c β τ_f c) ∧
    D.HasTypeDecl Tn T_d ∧
    ((∃ (R₁ R₂ : PathElems) (P₁ : BC.PathElems) (u₁ : Value) (t : BC.Ty) (Α' : BC.LftSet),
        P = R₁ ++ R₂ ∧ vs[k].SLPathFP R₁ P₁ ∧ Read vs[k] R₁ u₁ ∧
        BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ₀ Ω) Α' u₁.toBC t ∧
        BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ t) ∨
      (∃ (t : BC.Ty) (Α' : BC.LftSet),
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α'
          (Value.activatedResLoan a' τ_p τ_c β τ_f c).toBC t ∧
        BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P' t ∧
        ¬ ∃ (α' : Option Lifetime) (Pp C' : BC.Ty) (β' : Option Lifetime) (F : BC.Ty),
          t = .resLoan α' Pp C' β' F ∧ BC.LftGe (Env.hctx Γ₀ Ω) a' α' ∧
          BC.LftLe (Env.hctx Γ₀ Ω) β β' ∧ BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) ∅ Pp τ_p ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (BC.LftSet.filterLe (Env.hctx Γ₀ Ω) a' Α') τ_c
            C' ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' τ_f F ∧ Pp.WellFormed D Δ.toBC) ∨
      (∃ (α' : Option Lifetime) (Pp C' : BC.Ty) (β' : Option Lifetime) (F : BC.Ty)
        (Α' : BC.LftSet) (F'' : BC.Ty),
        BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P'
          (.resLoan α' Pp C' β' F) ∧
        BC.LftGe (Env.hctx Γ₀ Ω) a' α' ∧ BC.LftLe (Env.hctx Γ₀ Ω) β β' ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) ∅ Pp τ_p ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (BC.LftSet.filterLe (Env.hctx Γ₀ Ω) a' Α') τ_c C' ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' τ_f F ∧ Pp.WellFormed D Δ.toBC ∧
        ((BC.AlphaRetarget (Env.hctx Γ₀ Ω) Α'
            (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] P) ∧
            ¬ Env.PassSyncAdm_m494A D Δ Γ₀ Ω a β τ_f F) ∨
          BC.Ty.TgtShrOn_m482I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P') ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω)
          (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] P) τ_f
          F'' ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) Α' F'' F ∧ F''.eraseLifetimes = τ_f.eraseLifetimes ∧
        ∀ X, BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω)
            (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] P)
            τ_f X →
          BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) Α' X F → ¬ Env.PassSyncAdm_m494A D Δ Γ₀ Ω a β τ_f X))

/-- **The pass's SYNC-F datum built from the descent** (round m494A): at the structural shape
    `Env.PassSyncShapeD_m494A`, INDEX-UP on the fold field (`Value.indexUpField_m494A`) reaches `u`;
    at the Subtype-ReservedLoan congruence the image's future (under INDEX-UP's retarget), else the
    loan-keeping future (`BC.SubtypeTF.loanKeep_m494A`), else any NORM-good future in between gives
    an `Env.ActSyncDataLK_m494A`, i.e. the pass's `Env.PassSyncFAt_m484A`
    (`Env.ActSyncDataLK_m494A.passSyncF_m494A`): the state is a `Env.PassSyncShapeG_m484A`.
    Otherwise a leftover `Env.PassSyncLeftD_m494A`. -/
theorem Env.passSyncShapeD_m494A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω) {π : Path} {x : String} {root : Value} {a : Lifetime}
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) (hpa : root.PinAlong π.projs)
    (hsh : Env.PassSyncShapeD_m494A root π) :
    Env.PassSyncShapeG_m484A D Δ Γ₀ Ω root π a ∨ Env.PassSyncLeftD_m494A D Δ Γ₀ Ω root π a := by
  obtain ⟨Q₀, P, S₁, T, Tn, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P', a', τ_p₁, τ_c₁, β, τ_f, c, m, hπ,
    hrK₀, hP, hrN, hch⟩ := hsh
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpa' : root.PinAlong ((Q₀ ++ .field k :: P) ++ .loan :: (S₁ ++ T)) := hπ ▸ hpa
  have hQ₀s : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀
      (Value.PinAlong.prefix (B := .field k :: P) (Value.PinAlong.prefix hpa'))
  have hwfK := Value.WellFormed.read_at_spine hrK₀ (hwf.bindingsWf _ hmem) hQ₀s
  have hrQ : Read root (Q₀ ++ .field k :: P) (.activatedResLoan a' τ_p₁ τ_c₁ β τ_f c) :=
    hrK₀.append (Read.cons_iff.mpr
      ⟨vs[k], by simp [Value.childAt, List.getElem?_eq_getElem hk], hrN⟩)
  have hgo : ∀ X, Env.ActSyncDataLK_m494A D Δ Γ₀ Ω root (Q₀ ++ .field k :: P)
      (.activatedResLoan a' τ_p₁ τ_c₁ β τ_f c) X → Env.PassSyncAdm_m494A D Δ Γ₀ Ω a β τ_f X →
      Env.PassSyncShapeG_m484A D Δ Γ₀ Ω root π a :=
    fun X hsd hadm => ⟨Q₀ ++ .field k :: P, S₁, T, a', τ_p₁, τ_c₁, β, τ_f, X, c, m, hπ, hrQ, hch,
      hadm.2.2.2, .inl (hsd.passSyncF_m494A hwf hget)⟩
  obtain ⟨T_d, hT, hk', hdesc⟩ := Value.indexUpField_m494A hD hwfK (.emptyDead rfl) hk hP hrN
  rcases hdesc with ⟨t, Α', hs, hTg, hI, hreb⟩ | ⟨R₁, R₂, P₁, u₁, t, Α', hR, hs₁, hr₁, hj, hTg⟩
  · by_cases hcg : ∃ (α' : Option Lifetime) (Pp C' : BC.Ty) (β' : Option Lifetime) (F : BC.Ty),
        t = .resLoan α' Pp C' β' F ∧ BC.LftGe (Env.hctx Γ₀ Ω) a' α' ∧
        BC.LftLe (Env.hctx Γ₀ Ω) β β' ∧ BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) ∅ Pp τ_p₁ ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (BC.LftSet.filterLe (Env.hctx Γ₀ Ω) a' Α') τ_c₁
          C' ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' τ_f F ∧ Pp.WellFormed D Δ.toBC
    · obtain ⟨α', Pp, C', β', F, rfl, hge, hle, hp, hc, hf, hwP'⟩ := hcg
      have mk : ∀ X, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' X F →
          BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω)
            (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] P)
            τ_f X →
          X.WellFormed D Δ.toBC → X.ValidLifetimes (Env.hctx Γ₀ Ω) →
          X.eraseLifetimes = τ_f.eraseLifetimes →
          Env.ActSyncDataLK_m494A D Δ Γ₀ Ω root (Q₀ ++ .field k :: P)
            (.activatedResLoan a' τ_p₁ τ_c₁ β τ_f c) X :=
        fun X hFF hfI hwF hvF herase =>
          ⟨Q₀, Tn, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, P', a', τ_p₁, τ_c₁, β, τ_f, c, T_d,
            hk', α', Pp, C', β', F, Α', rfl, hQ₀s, hrK₀, .emptyDead rfl, hP, hrN, rfl, hT, hreb,
            hwP', hge, hle, hp, hc, hFF, hfI, hwF, hvF, herase⟩
      by_cases hR : BC.AlphaRetarget (Env.hctx Γ₀ Ω) Α'
          (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] P) ∧
          Env.PassSyncAdm_m494A D Δ Γ₀ Ω a β τ_f F
      · exact .inl (hgo F (mk F (.refl rfl) (BC.Subtype.retarget_alpha hf.toSubtype hR.1)
          hR.2.1 hR.2.2.1 hR.2.2.2.1) hR.2)
      obtain ⟨F'', h₁, h₂, h₃⟩ := BC.SubtypeTF.loanKeep_m494A _ (Nat.lt_succ_self _) hf
        (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] P)
      by_cases hA : Env.PassSyncAdm_m494A D Δ Γ₀ Ω a β τ_f F''
      · exact .inl (hgo F'' (mk F'' (h₂.toTransFree hD hA.1) h₁ hA.1 hA.2.1 hA.2.2.1) hA)
      by_cases hex : ∃ X, BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω)
          (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] P) τ_f X ∧
          BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) Α' X F ∧ Env.PassSyncAdm_m494A D Δ Γ₀ Ω a β τ_f X
      · obtain ⟨X, hX₁, hX₂, hXA⟩ := hex
        exact .inl (hgo X (mk X (hX₂.toTransFree hD hXA.1) hX₁ hXA.1 hXA.2.1 hXA.2.2.1) hXA)
      · exact .inr ⟨Q₀, P, S₁, T, Tn, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P', a', τ_p₁, τ_c₁, β, τ_f,
          c, T_d, hk', hπ, hrK₀, hP, hrN, hT, .inr (.inr ⟨α', Pp, C', β', F, Α', F'', hTg, hge,
            hle, hp, hc, hf, hwP', hI.imp_left (fun hup => ⟨hup, fun hF => hR ⟨hup, hF⟩⟩), h₁,
            h₂, h₃, fun X hX₁ hX₂ hXA => hex ⟨X, hX₁, hX₂, hXA⟩⟩)⟩
    · exact .inr ⟨Q₀, P, S₁, T, Tn, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P', a', τ_p₁, τ_c₁, β, τ_f,
        c, T_d, hk', hπ, hrK₀, hP, hrN, hT, .inr (.inl ⟨t, Α', hs, hTg, hcg⟩)⟩
  · exact .inr ⟨Q₀, P, S₁, T, Tn, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P', a', τ_p₁, τ_c₁, β, τ_f, c,
      T_d, hk', hπ, hrK₀, hP, hrN, hT, .inl ⟨R₁, R₂, P₁, u₁, t, Α', hR, hs₁, hr₁, hj, hTg⟩⟩

end BorrowCheck.LLBCA
