module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.IndexUp489

/-!
# SYNC with a chosen (loan-keeping) future on a loan spine (round m494A)

`reports/bc3-wA-m494.md`. Round m489A's SYNC datum on a loan spine (`Env.ActSyncDataLS_m489A`)
re-chooses a stale activated reserved loan `u = ARL(a, τ_p, τ_c, β, τ_f, c)` with the future `F` of
the descent's image `⌊α' res (Pp|C') β' F⌋` at the descent index `Α'`, and needs INDEX-UP's first
disjunct `Α' ⊑ Ιv` (`Ιv` the node's LLBCα index) to move `τ_f ≤ F` to `Ιv`. When the descent's
target path crosses a target shared-loan type node (INDEX-UP's escape, m492I's crate SLRH) that
retarget fails; m492I's LOAN-KEEPING future `F''` (keep the source's shared-loan types, take `F`'s
choices inside) satisfies `τ_f ≤ F''` at `Ιv` and `F'' ≤ F` at `Α'`.

* **`Env.ActSyncDataLK_m494A`** — SYNC's data with a CHOSEN future `F''`: the descent's congruence
  data at the image future `F` and the descent index `Α'` (no `hup`), `F'' ≤ F` at `Α'`,
  `τ_f ≤ F''` at the node's LLBCα index, `F''` well formed, valid and erase-equal to `τ_f`.
* **`Env.actLower_syncLK_m494A`** — it is an `Env.ActLowerStep` (exit cascade kind 4).
* `Env.ActSyncDataLS_m489A.toLK_m494A` — round m489A's datum is the case `F'' = F`.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### The loan-keeping future (m492I) from a trans-free comparison -/

/-- The lifetime erasure forgets a shared-loan region. -/
theorem Ty.eraseLifetimes_shrLoan_m494A (α : Option Lifetime) (τ : Ty) :
    (Ty.shrLoan α τ).eraseLifetimes = .shrLoan none τ.eraseLifetimes := by
  cases α with
  | none => simp [Ty.eraseLifetimes, Ty.mapOptLifetimes, LftVar.mapFree, LftVar.ofOpt]
  | some a => simp [Ty.eraseLifetimes, Ty.mapOptLifetimes, LftVar.mapFree, LftVar.ofOpt]

/-- The lifetime erasure forgets a mutable-loan region. -/
theorem Ty.eraseLifetimes_mutLoan_m494A (α : Option Lifetime) (τ : Ty) :
    (Ty.mutLoan α τ).eraseLifetimes = .mutLoan none τ.eraseLifetimes := by
  cases α with
  | none => simp [Ty.eraseLifetimes, Ty.mapOptLifetimes, LftVar.mapFree, LftVar.ofOpt]
  | some a => simp [Ty.eraseLifetimes, Ty.mapOptLifetimes, LftVar.mapFree, LftVar.ofOpt]

/-- **The loan-keeping future** (round m494A; m492I's `F''`, `reports/bc3-wI-m492.md` cp. 1): from
    a trans-free comparison `τ ≤ τ'` at `Α` and ANY index `Ι`, a type `X` with `τ ≤ X` at `Ι`,
    `X ≤ τ'` at `Α`, and the erasure of `τ`. Built along the derivation: at a node whose comparison
    already holds at `Ι` (with `τ'`'s erasure equal to `τ`'s) `X` takes the target `τ'`; a source
    shared-loan layer that the target drops (Subtype-SharedLoan-Subsumed / -Dead-Left — the rules
    that READ the index) is KEPT; a target layer the source lacks (Subtype-SharedLoan-Right,
    Subtype-MutableLoan-Right) is dropped; congruences of shared / mutable loans and boxes take the
    target's region and recurse; any other node keeps the source (`X = τ`). The construction is
    classical (whether a node's comparison holds at `Ι` is not decided). -/
theorem SubtypeTF.loanKeep_m494A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (N : Nat) {Α : LftSet} {τ τ' : Ty}, τ.size + τ'.size < N →
      SubtypeTF D Δ Γ Α τ τ' → ∀ Ι : LftSet, ∃ X : Ty,
        Subtype D Δ Γ Ι τ X ∧ Subtype D Δ Γ Α X τ' ∧ X.eraseLifetimes = τ.eraseLifetimes := by
  intro N
  induction N with
  | zero =>
      intro Α τ τ' hN
      exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
  intro Α τ τ' hN h Ι
  by_cases htop : Subtype D Δ Γ Ι τ τ' ∧ τ'.eraseLifetimes = τ.eraseLifetimes
  · exact ⟨τ', htop.1, .refl, htop.2⟩
  have hfb : ∃ X : Ty, Subtype D Δ Γ Ι τ X ∧ Subtype D Δ Γ Α X τ' ∧
      X.eraseLifetimes = τ.eraseLifetimes := ⟨τ, .refl, h.toSubtype, rfl⟩
  cases h with
  | shrLoan he₀ he₁ hle hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin (insert _ Ι)
      refine ⟨.shrLoan _ X, .shrLoanOld rfl rfl hle h₁, .shrLoanOld rfl rfl .refl h₂, ?_⟩
      rw [Ty.eraseLifetimes_shrLoan_m494A, Ty.eraseLifetimes_shrLoan_m494A, h₃]
  | shrLoanSubsumed he₀ he₁ hmem hle hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin (insert _ Ι)
      refine ⟨.shrLoan _ X, .shrLoanOld rfl rfl .refl h₁,
        .shrLoanSubsumedOld rfl rfl (by decide) hmem hle h₂, ?_⟩
      rw [Ty.eraseLifetimes_shrLoan_m494A, Ty.eraseLifetimes_shrLoan_m494A, h₃]
  | shrLoanDeadLeft he₀ he₁ hd hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin (insert _ Ι)
      refine ⟨.shrLoan _ X, .shrLoanOld rfl rfl .refl h₁,
        .shrLoanDeadLeftOld rfl rfl (by decide) hd h₂, ?_⟩
      rw [Ty.eraseLifetimes_shrLoan_m494A, Ty.eraseLifetimes_shrLoan_m494A, h₃]
  | shrLoanRight he₀ he₁ hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin Ι
      exact ⟨X, h₁, .shrLoanRightOld rfl rfl h₂, h₃⟩
  | box he₀ he₁ hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin Ι
      refine ⟨.box X, .box rfl rfl h₁, .box rfl rfl h₂, ?_⟩
      simp only [Ty.eraseLifetimes, Ty.mapOptLifetimes] at h₃ ⊢
      rw [h₃]
  | mutLoan he₀ he₁ hle hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin Ι
      refine ⟨.mutLoan _ X, .mutLoan rfl rfl hle h₁, .mutLoan rfl rfl .refl h₂, ?_⟩
      rw [Ty.eraseLifetimes_mutLoan_m494A, Ty.eraseLifetimes_mutLoan_m494A, h₃]
  | mutLoanRight he₀ he₁ hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin Ι
      exact ⟨X, h₁, .mutLoanRightOld rfl rfl h₂, h₃⟩
  | mutLoanDeadLeft he₀ he₁ hd hin =>
      subst he₀ he₁
      obtain ⟨X, h₁, h₂, h₃⟩ := ih (by simp only [Ty.size] at hN; omega) hin Ι
      refine ⟨.mutLoan _ X, .mutLoan rfl rfl .refl h₁,
        .mutLoanDeadLeftOld rfl rfl (by decide) hd h₂, ?_⟩
      rw [Ty.eraseLifetimes_mutLoan_m494A, Ty.eraseLifetimes_mutLoan_m494A, h₃]
  | refl | literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
    | shrBorrow | resLoan | resBorrow | resLoanLeft | resBorrowLeft | resLoanRight
    | resBorrowRight | tuple | bot | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRightForget
    | adt | cons | consAdt | adtStruct | adtStructAdt | fnPtr | variants | consVariants
    | variantsAdt | adtVariants | variantsStruct | variantsCons =>
      exact hfb

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **INDEX-UP at a field of a folded value** (round m494A; `Value.indexUp_m489A` with the field
    typing of a well-formed fold, as `Value.fieldDescTr_of_wf_m457I`): the descent of the field type
    along a loan-spine path of the field reaches the node read there (with INDEX-UP's index fact)
    or judges a node above it. -/
theorem Value.indexUpField_m494A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} {R : PathElems} {R' : BC.PathElems} {u : Value} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γh Α ad)
    (hζ : BC.LftDead Γh ζ)
    (hk : k < vs.length) (hsR : vs[k].SLPathFP R R') (hru : Read vs[k] R u) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      (∃ t Α', BC.SubtypeTF D Δ.toBC Γh Α' u.toBC t ∧
        BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' t ∧
        (BC.AlphaRetarget Γh Α' (Value.alphaAt Γh Α vs[k] R) ∨
          BC.Ty.TgtShrOn_m482I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R') ∧
        ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC R' u.toBC w σ' → BC.SubtypeTF D Δ.toBC Γh Α' w t →
          BC.SubtypeTF D Δ.toBC Γh Α σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
      (∃ (R₁ R₂ : PathElems) (P₁ : BC.PathElems) (u₁ : Value) (t : BC.Ty) (Α' : BC.LftSet),
        R = R₁ ++ R₂ ∧ vs[k].SLPathFP R₁ P₁ ∧ Read vs[k] R₁ u₁ ∧
        BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' u₁.toBC t ∧
        BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ t) := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
    BC.LftCtx.killOpt_of_dead_m556A hζ] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  refine ⟨T_d, hT, hk', ?_⟩
  rcases Value.indexUp_m489A hD hwfk (hty trivial k hk hk') hsR hru with
    ⟨t, Α', hs, hTg, hI, hr⟩ | ⟨R₁, R₂, P₁, u₁, t, Α', hR, hs₁, hr₁, hj, hTg, -, -⟩
  · exact .inl ⟨t, Α', hs, hTg, hI, hr⟩
  · exact .inr ⟨R₁, R₂, P₁, u₁, t, Α', hR, hs₁, hr₁, hj, hTg⟩

/-- **INDEX-UP at an activated node's content** (round m494A; `Value.actDescUp_m489A` read at the
    value level, as `Value.indexUp_m489A`): the descent of the stored typing along a loan-spine path
    of the content reaches the node read there (with INDEX-UP's index fact) or judges a node above
    it. -/
theorem Value.actIndexUp_m494A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c n : Value} {τ_s : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hD : D.WellFormed) (hwfu : u.WellFormed D Δ Γh Α ad) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hsR : c.SLPathFP R R') (hrn : Read c R n) :
    (∃ t Α', BC.SubtypeTF D Δ.toBC Γh Α' n.toBC t ∧ BC.Ty.TgtAlong_m457I D τ_s R' t ∧
        (BC.AlphaRetarget Γh Α' (Value.alphaAt Γh Α c R) ∨ BC.Ty.TgtShrOn_m482I D τ_s R') ∧
        ∀ w σ', BC.Ty.LoanReplaceFP c.toBC R' n.toBC w σ' → BC.SubtypeTF D Δ.toBC Γh Α' w t →
          BC.SubtypeTF D Δ.toBC Γh Α σ' τ_s) ∨
      (∃ (R₁ R₂ : PathElems) (P₁ : BC.PathElems) (u₁ : Value) (t : BC.Ty) (Α' : BC.LftSet),
        R = R₁ ++ R₂ ∧ c.SLPathFP R₁ P₁ ∧ Read c R₁ u₁ ∧
        BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' u₁.toBC t ∧ BC.Ty.TgtAlong_m457I D τ_s P₁ t) := by
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  rcases Value.actDescUp_m489A hD hwfu hs hc hsR hrn with
    ⟨t, Α', hs', -, hT, -, -, hI, hr⟩ | ⟨P₁, P₂, u₁, t, Α', hP, hst, hj, -, hT, -, -, -, -⟩
  · exact .inl ⟨t, Α', hs', hT, (hsR.idxUp_m489A hD hwfc hI).imp_right (·.toTgtShrOn), hr⟩
  · obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := hsR.split_fwv hP hst
    obtain ⟨N, hN, -⟩ := Read.split hrn
    have hst' := hs₁.read_toBC hN
    cases BC.Ty.LoanAtFP.det_fwv hst hst'
    exact .inr ⟨R₁, R₂, P₁, N, t, Α', rfl, hs₁, hN, hj, hT⟩

/-- Proof-only (round m494A): **SYNC's data on a loan spine with a chosen future `F''`** — the
    descent's Subtype-ReservedLoan congruence data at the image `⌊α' res (Pp|C') β' F⌋` and the
    descent index `Α'` (with the rebuild of the field typing through `BC.Ty.LoanReplaceFP`), and
    a future `F''` between the stored future and the image's: `F'' ≤ F` at `Α'` and `τ_f ≤ F''` at
    the node's LLBCα index (the index LLBCα's header raise and content re-check read). With
    `F'' = F` and INDEX-UP's retarget this is round m489A's `Env.ActSyncDataLS_m489A`
    (`Env.ActSyncDataLS_m489A.toLK_m494A`); off INDEX-UP's escape, `F''` is the loan-keeping future.
    Round m556A (R-ANC-D): the container's anchor `ζ` is any DEAD anchor (`none` included). -/
def Env.ActSyncDataLK_m494A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (u : Value) (F'' : BC.Ty) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (hk : k < vs.length) (P : PathElems) (P' : BC.PathElems) (a : Option Lifetime)
    (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (α' : Option Lifetime) (Pp C' : BC.Ty) (β' : Option Lifetime) (F : BC.Ty) (Α' : BC.LftSet),
    Q = Q₀ ++ .field k :: P ∧ root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ BC.LftDead (Env.hctx Γ Ω) ζ ∧
    vs[k].SLPathFP P P' ∧ Read vs[k] P u ∧ u = .activatedResLoan a τ_p τ_c β τ_f c ∧
    D.HasTypeDecl T T_d ∧
    (∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P' (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC
        w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.resLoan α' Pp C' β' F) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Pp.WellFormed D Δ.toBC ∧
    BC.LftGe (Env.hctx Γ Ω) a α' ∧ BC.LftLe (Env.hctx Γ Ω) β β' ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ Pp τ_p ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) a Α') τ_c C' ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' F'' F ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) τ_f F'' ∧
    F''.WellFormed D Δ.toBC ∧ F''.ValidLifetimes (Env.hctx Γ Ω) ∧
    F''.eraseLifetimes = τ_f.eraseLifetimes

/-- **Round m489A's SYNC datum is the case `F'' = F`** (round m494A): INDEX-UP's retarget moves the
    descent's `τ_f ≤ F` at `Α'` to the node's LLBCα index; `F ≤ F` by reflexivity. -/
theorem Env.ActSyncDataLS_m489A.toLK_m494A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {Q : PathElems} {u : Value} {F : BC.Ty}
    (hsd : Env.ActSyncDataLS_m489A D Δ Γ Ω root Q u F) :
    Env.ActSyncDataLK_m494A D Δ Γ Ω root Q u F := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, P', a, τ_p, τ_c, β, τ_f, c, T_d, hk', α',
    Pp, C', β', Α', hQ, hQ₀, hrK, hζ, hP, hrN, hu, hT, hreb, hup, hwfQ, hvQ, hge, hle, hp, hc, hf,
    herase⟩ := hsd
  obtain ⟨-, -, hwP', -, hwF, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwfQ
  obtain ⟨-, -, -, -, hvF⟩ := BC.Ty.ValidLifetimes_resLoan.mp hvQ
  exact ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, P', a, τ_p, τ_c, β, τ_f, c, T_d, hk', α',
    Pp, C', β', F, Α', hQ, hQ₀, hrK, hζ, hP, hrN, hu, hT, hreb, hwP', hge, hle, hp, hc, .refl rfl,
    BC.Subtype.retarget_alpha hf.toSubtype hup, hwF, hvF, herase⟩

/-- **SYNC with a chosen future is an ActLOWER** (round m494A; `Env.actLower_syncLS_m489A` with the
    index premise replaced by `τ_f ≤ F''` at the node's LLBCα index): the header raise and the
    content's re-check are `τ_f ≤ F''` at that index; the field re-check is the descent's rebuild
    with the Subtype-ReservedLoan congruence at `Α'`, whose future premise is `F'' ≤ F`. -/
theorem Env.actLower_syncLK_m494A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u : Value} {F'' : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q⟩)
    (hsd : Env.ActSyncDataLK_m494A D Δ Γ Ω root Q u F'') :
    ∃ out, Write root Q (u.arlSetFuture_m335A F'') out ∧
      Env.ActLowerStep D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, P', a, τ_p, τ_c, β, τ_f, c, T_d, hk', α',
    Pp, C', β', F, Α', rfl, hQ₀, hrK, hζ, hP, hrN, rfl, hT, hreb, hwP', hge, hle, hp, hc, hFF, hfI,
    hwF, hvF, herase⟩ := hsd
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hnwf := Value.WellFormed.read_at_spine hrN (hwfK.foldedField hk).1
    (Value.LoanSpineAlong.foldedSpine P hP.loanSpine)
  have hnwf₀ := hnwf
  obtain ⟨-, hNty, -, hcty⟩ := hnwf₀
  obtain ⟨hpc, hpf, hwp, hwc, hwf_f, hcla, hclb⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  have hpF : BC.Compat D τ_p F'' := hpf.trans (hfI.wf_compat hD hwf_f)
  have hhdr : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      (.resLoan a τ_p τ_c β τ_f) (.resLoan a τ_p τ_c β F'') :=
    .resLoan rfl rfl .refl .refl .refl .refl hfI
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      c.toBC (.mutLoan β F'') :=
    .trans hcty (.mutLoan rfl rfl .refl hfI)
  obtain ⟨f', hwP⟩ := read_write_exists hrN (Value.activatedResLoan a τ_p τ_c β F'' c)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  refine ⟨out, Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK,
    x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, F'', c, f',
    hget, hQ₀, hrK, hwK, hwfK, hP.loanSpine, hrN, hwP, hhdr,
    BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpF, hwp, hwc, hwF, hcla, hclb⟩, hvF, hre, ?_, hnwf, ?_,
    ⟨herase, fun h => absurd hcur (Nat.not_lt.mpr h), fun _ => hcf⟩, rfl⟩
  · exact fun h => absurd hcur (Nat.not_lt.mpr h)
  · intro T_d' hT' _
    cases hT.unique hT'
    rw [BC.LftCtx.killOpt_of_dead_m556A hζ]
    exact (hreb _ _ (hP.write_toBC hrN hwP)
      (.resLoan (by simp [Value.toBC]) rfl hge hle hp hc hFF hwP')).toSubtype

end BorrowCheck.LLBCA
