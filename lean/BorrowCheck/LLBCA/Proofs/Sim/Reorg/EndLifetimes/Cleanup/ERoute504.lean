module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDescX469
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ResGood504

/-!
# E-ROUTE: the descent state at a reserved-loan stop at the site's own node (round m504B, P9′)

`reports/bc3-wB-m504.md`; design m499I (`reports/bc3-wI-m499.md` cp. 5 (a)) and m502C's E-ROUTE
(`reports/bc3-wC-m502.md` cp. 3, 7; BC side kernel-checked there as `eroute_m502C`).

At the main class of the reserved-type residue (`ArlEscN_m504B`: the field's own descent reaches
the activation site's reservation `N = RL(true, ℓ, α₀, α, τ_p, v_c, …, β, τ_f, τs)` and `N`'s typing
keeps a reserved-loan target `t₁ = res_loan(α', p', c', β', f')` by Subtype-Refl or the
Subtype-ReservedLoan congruence), **the descent state holds at the descent's own index `A₁`** with
the guard `e := c'` (the congruence's current premise), as soon as `α'` is dead and the target's
dead clause holds (`&α' mut (p' | c')` forgettable outside at `∅`, the form of Endable-ReservedLoan's
dead clause): its forgettability gives `&∅ mut (τ_p | c')` forgettable (the promise is contravariant),
and `mut_loan(β, F) ≤TF t₁` by the trans-free Subtype-ReservedLoan-Right over the mutable-loan
congruence instantiates the rebuild. No forgettability of the future `F`, no RightForget, no index
alignment. A dead `α` makes `α'` dead (`α' ≤ α`).

Round m519A (`reports/bc3-wA-m519.md`): the dead clause is read off the refined descent's path
component (`WDGood_m519A`), so E-ROUTE applies below a holder too (m502C's crate KH), and the
existential-constructor escape of `ArlEscNResE_m504B` is gone.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- **ENDABLE-RES's last step** (m502C, `endableRes_forg_m502C`): the dead clause of a reserved-loan
    type (`&α' mut (p' | c')` forgettable outside, `α'` dead) and a promise `p'` below `τ_p` make
    `&∅ mut (τ_p | c')` forgettable outside. -/
theorem BC.Forgettable.resClause_m504B (hD : D.WellFormed) {α' : Option Lifetime}
    {p' c' τ_p : BC.Ty} (hα' : BC.LftDead Γ α') (hwmb : (BC.Ty.mutBorrow α' p' c').WellFormed D Δ)
    (hcl : BC.Forgettable D Δ Γ ∅ false (.mutBorrow α' p' c'))
    (hp : BC.Subtype D Δ Γ ∅ p' τ_p) :
    BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p c') := by
  obtain ⟨hcp, hfc⟩ := hcl.mutBorrow_inv hD hwmb
  rw [BC.LftCtx.kill_eq_of_dead hα'] at hcp
  have hcτ : BC.Subtype D Δ (Γ.killOpt none) ∅ c' τ_p := .trans hcp hp
  exact .mutBorrow (β := none) rfl hcτ ((hfc.change_alpha_inside))

/-- Proof-only (round m504B): **the reserved-loan stop at the end node, its target's reservation
    lifetime and two first components named** (`ArlEscN_m504B` with the target
    `res_loan(α', p', c', b, f)`, `α'` an optional free lifetime). Round m519A: the image is intact or a
    reserved type strictly above (a holder), and the target's path component is recorded. -/
def ArlEscNX_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (α' : Option Lifetime) (p' c' : BC.Ty) : Prop :=
  ∃ (N : Value) (A₁ : BC.LftSet) (b : Option BC.LftVar) (f : BC.Ty),
    Read v P N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC (.resLoan α' p' c' b f) ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC (.resLoan α' p' c' b f) → Write v P u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ResStop_m504B D Δ Γ A₁ N.toBC (.resLoan α' p' c' b f) ∧
    ((WDImgI_m469B D v t P (.resLoan α' p' c' b f) ∧ v.ResFreeAbove_m469B P) ∨
      Value.ResTyAbove_m504B D v t P) ∧
    WDGood_m519A D Δ Γ t (.resLoan α' p' c' b f)

/-- Proof-only (round m504B): **what E-ROUTE leaves of the reserved-loan stop at the end node**: the
    target's reservation lifetime `α'` is live (then so is the site's `α`, `α' ≤ α`), or `α'` is dead
    and the target's dead clause fails (`&α' mut (p' | c')` not forgettable outside at `∅`). -/
def ArlEscNRes_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (α' : Option Lifetime) (p' c' : BC.Ty), ArlEscNX_m504B D Δ Γ v P A t α' p' c' ∧
    (¬ BC.LftDead Γ α' ∨ ¬ BC.Forgettable D Δ Γ ∅ false (.mutBorrow α' p' c'))

/-- **E-ROUTE** (round m504B, P9′; m502C's `eroute_m502C` at the value level): at the reserved-loan
    stop at the end node `N` (the activation site's reservation), either the descent state holds at
    the descent's own index with the guard `e := c'`, or the stop is in the residue
    `ArlEscNRes_m504B` (`α'` live, or its dead clause failing). -/
theorem ArlEscN_m504B.eroute_m504B (hD : D.WellFormed) {v : Value} {P : PathElems}
    {A : BC.LftSet} {t : BC.Ty} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs_l : List BC.Ty}
    (hrc : Read v P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hwN : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC.WellFormed D Δ)
    (h : ArlEscN_m504B D Δ Γ v P A t) :
    ArlGoal_m329A D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l) v P A t ∨
      ArlEscNRes_m504B D Δ Γ v P A t := by
  obtain ⟨N, A₁, a, b, p, c, f, hrN, hsN, hreb, hrs, hIX, hgd⟩ := h
  cases Read.det hrN hrc
  have hwt : (BC.Ty.resLoan a p c b f).WellFormed D Δ := hsN.toSubtype.wf_fwd hD hwN
  obtain ⟨hpc, hpf, hwp, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwt
  /- the target's reservation lifetime is a free optional lifetime; the stop's data -/
  obtain ⟨α', β', hα'a, hβ'b, hguard, hpro, hmut⟩ : ∃ α' β' : Option Lifetime,
      a = α' ∧ b = β' ∧ BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α A₁) v_c.toBC c ∧
      BC.Subtype D Δ Γ ∅ p τ_p ∧
      BC.SubtypeTF D Δ Γ A₁ (.mutLoan β (latestFuture τ_f τs_l)) (.mutLoan b f) := by
    rcases hrs with he | ⟨α₂, α'', β₂, β'', τ_p₂, τ'_p, τ_c₂, τ'_c, τ_f₂, τ'_f, hσ, ht, -, hle,
        hp, hc, hf, -⟩
    · simp only [Value.toBC, BC.Ty.resLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨α, β, rfl, rfl, (BC.SubtypeTF.refl rfl).toSubtype, (BC.SubtypeTF.refl rfl).toSubtype,
        .refl rfl⟩
    · simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hσ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hσ
      simp only [BC.Ty.resLoan.injEq] at ht
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
      exact ⟨α'', β'', rfl, rfl, hc.toSubtype, hp.toSubtype, .mutLoan rfl rfl hle hf⟩
  subst hα'a hβ'b
  by_cases hd : BC.LftDead Γ α'
  · by_cases hcl : BC.Forgettable D Δ Γ ∅ false (.mutBorrow α' p c)
    · left
      have hwmb : (BC.Ty.mutBorrow α' p c).WellFormed D Δ :=
        BC.Ty.WellFormed.mutBorrow_iff.mpr
          ⟨hpc, hwp, hwc, (BC.Ty.WellFormed.resLoan_iff.mp hwt).2.2.2.2.2.1⟩
      refine ⟨A₁, c, hguard, BC.Forgettable.resClause_m504B hD hd hwmb hcl hpro,
        fun u v' hu hw => hreb u v' (hu _ ?_) hw⟩
      exact .resLoanRight rfl hd hpc (hpc.symm.trans hpf) hmut hwp hwc
    · exact .inr ⟨α', p, c, ⟨_, A₁, _, f, hrN, hsN, hreb, hrs, hIX, hgd⟩, .inr hcl⟩
  · exact .inr ⟨α', p, c, ⟨_, A₁, _, f, hrN, hsN, hreb, hrs, hIX, hgd⟩, .inl hd⟩

/-! ### The target's dead clause from the endable root (ENDABLE-RES along the image) -/

/-- Proof-only (round m504B): **a constructed value of a constructor with existential lifetimes at a
    strict prefix of `P`** (the landing image of a folded ADT type at such a node instantiates the
    existentials by `∅`, which the transparent paths of `BC.Ty.GPath_m256A` do not follow). Merge
    with sets of variants (round m637A): or a set-of-variants value, or an ADT value entered at a
    set of variants, at a strict prefix of `P` (the transparent paths have no step into a set of
    variants). -/
def Value.ExCtorAlong_m504B (D : BC.DeclCtx) (v : Value) (P : PathElems) : Prop :=
  (∃ (P₀ : PathElems) (e : PathElem) (P₁ : PathElems) (T : String) (n : Nat)
    (h : Option AdtHeader) (τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    P = P₀ ++ e :: P₁ ∧ Read v P₀ (.adt T n true h τs' vs ηs ζ φ) ∧ D.HasTypeDecl T T_d ∧
      T_d.ctorExists n ≠ []) ∨
  ∃ (P₀ : PathElems) (e : PathElem) (P₁ : PathElems) (N : Value),
    P = P₀ ++ e :: P₁ ∧ Read v P₀ N ∧
      ((∃ T n τs vs V, N = .variants T n τs vs V) ∨
        ∃ T n c h τs vs ηs ζ φ, N = .adt T n c h τs vs ηs ζ φ)

/-- `Value.ExCtorAlong_m504B` below a child. -/
theorem Value.ExCtorAlong_m504B.cons {v w : Value} {e : PathElem} {P : PathElems}
    (hc : v.childAt e = some w) (h : w.ExCtorAlong_m504B D P) : v.ExCtorAlong_m504B D (e :: P) := by
  rcases h with ⟨P₀, e', P₁, T, n, hh, τs', vs, ηs, ζ, φ, T_d, rfl, hr, hd, hex⟩ |
    ⟨P₀, e', P₁, N, rfl, hr, hN⟩
  · exact .inl ⟨e :: P₀, e', P₁, T, n, hh, τs', vs, ηs, ζ, φ, T_d, rfl,
      Read.cons_iff.mpr ⟨w, hc, hr⟩, hd, hex⟩
  · exact .inr ⟨e :: P₀, e', P₁, N, rfl, Read.cons_iff.mpr ⟨w, hc, hr⟩, hN⟩

/-- A loan spine continues below a child. -/
theorem Value.LoanSpineAlong.child_m504B {v w : Value} {e : PathElem} {P : PathElems}
    (h : v.LoanSpineAlong false (e :: P)) (hc : v.childAt e = some w) : w.LoanSpineAlong false P :=
  Value.LoanSpineAlong.suffix_m404B [e] h (Read.cons_iff.mpr ⟨w, hc, .base rfl rfl⟩)

/-- **A landing image along a loan spine is a transparent path** (round m504B): every `StructAtD`
    step is a `BC.Ty.GPath_m256A` step (type-level loans, the future and the current of a reserved
    loan, a reserved borrow's promise through the borrow it stands for, conditionals, structural
    steps, a constructed ADT at its folded type at its existential-free instance), except at a `⊥`
    and at a constructed value of a constructor with existentials (`Value.ExCtorAlong_m504B`). -/
theorem Value.StructAtD.gpath_m504B {Θ : BC.LftCtx} :
    ∀ {v : Value} {τ : BC.Ty} {P : PathElems} {X : BC.Ty}, Value.StructAtD D true v τ P X →
      v.LoanSpineAlong false P →
      (∃ A, X = .bot A) ∨ v.ExCtorAlong_m504B D P ∨
        ∃ P', BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead Θ g) τ P' X := by
  intro v τ P X h
  induction h with
  | nil => exact fun _ => .inr (.inr ⟨[], .nil⟩)
  | tyIte => exact fun _ => .inl ⟨_, rfl⟩
  | botBelow => exact fun _ => .inl ⟨_, rfl⟩
  | tyMutLoan _ _ ih =>
      intro hL
      rcases ih hL with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨P', .mutLoan hp⟩)
  | tyShrLoan _ _ ih =>
      intro hL
      rcases ih hL with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨P', .shrLoan hp⟩)
  | tyMutLoanE _ ih =>
      intro hL
      rcases ih hL with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨P', .mutLoan hp⟩)
  | tyShrLoanE _ ih =>
      intro hL
      rcases ih hL with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨P', .shrLoan hp⟩)
  | tyResLoan _ _ _ ih =>
      intro hL
      rcases ih hL with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨P', .resLoan (.mutLoan hp)⟩)
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P _ _ ih =>
      intro hL
      have hc : (Value.resLoan true ℓ α₀ α τp w vis β₀ β τf τs).childAt .loan = some w := by
        simp [Value.childAt]
      rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr ⟨.loan :: P', .resLoanCur hp⟩)
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P _ ih =>
      intro hL
      have hc : (Value.ifThenElse s b w τ_i_0 τ').childAt .ifThenElse = some w := by
        simp [Value.childAt]
      rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · cases b with
        | true => exact .inr (.inr ⟨P', .ite0 hp⟩)
        | false => exact .inr (.inr ⟨P', .ite1 hp⟩)
  | @vIte s b w τ_i_0 τ' τ u P _ ih =>
      intro hL
      have hc : (Value.ifThenElse s b w τ_i_0 τ').childAt .ifThenElse = some w := by
        simp [Value.childAt]
      rcases ih (hL.child_m504B hc) with hb | hx | hp
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr hp)
  | vLoan hc _ _ _ ih =>
      intro hL
      rcases ih (hL.child_m504B hc) with hb | hx | hp
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr hp)
  | @box w τ u P _ ih =>
      intro hL
      have hc : (Value.box w).childAt .deref = some w := by simp [Value.childAt]
      rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr ⟨.deref :: P', .box hp⟩)
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P _ ih =>
      intro hL
      have hc : (Value.mutBorrow ℓ α₀ α τp0 τp w).childAt .deref = some w := by
        simp [Value.childAt]
      rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr ⟨.deref :: P', .mutBorrow hp⟩)
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P _ _ ih =>
      intro hL
      have hc : (Value.mutBorrow ℓ α₀ α τp0 τp w).childAt .deref = some w := by
        simp [Value.childAt]
      rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr ⟨.deref :: P', .resBorrow (.mutBorrow hp)⟩)
  | @tuple ws τs i w τ u P hw hτ _ ih =>
      intro hL
      have hc : (Value.tuple ws).childAt (.field i) = some w := by simpa [Value.childAt] using hw
      rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr ⟨.field i :: P', .tuple hτ hp⟩)
  | @cons T n c h τs' vs ηs ζ φ τs υs k w υ u P hw hυ _ ih =>
      intro hL
      have hc : (Value.adt T n c h τs' vs ηs ζ φ).childAt (.field k) = some w := by
        simpa [Value.childAt] using hw
      rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
      · exact .inl hb
      · exact .inr (.inl (hx.cons hc))
      · exact .inr (.inr ⟨.field k :: P', .cons hυ hp⟩)
  | @variants T n c h τs' vs ηs ζ φ τs Vv υs k w υ u P _ _ _ _ _ _ =>
      exact fun _ => .inr (.inl (.inr ⟨[], .field k, P, _, rfl, .base rfl rfl,
        .inr ⟨T, n, c, h, τs', vs, ηs, ζ, φ, rfl⟩⟩))
  | @vField T n τsF vs VF τF k w υ u P _ _ _ _ _ =>
      exact fun _ => .inr (.inl (.inr ⟨[], .field k, P, _, rfl, .base rfl rfl,
        .inl ⟨T, n, τsF, vs, VF, rfl⟩⟩))
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ u P hd hw hτ _ ih =>
      intro hL
      have hc : (Value.adt T n c h τs' vs ηs ζ φ).childAt (.field k) = some w := by
        simpa [Value.childAt] using hw
      cases c with
      | false => exact absurd hL (by simp [Value.LoanSpineAlong])
      | true =>
          by_cases hex : T_d.ctorExists n = []
          · rcases ih (hL.child_m504B hc) with hb | hx | ⟨P', hp⟩
            · exact .inl hb
            · exact .inr (.inl (hx.cons hc))
            · refine .inr (.inr ⟨.field k :: P', .adt (n := n) (γs := []) hd (by rw [hex]; rfl) (by simp) ?_ hp⟩)
              simpa using hτ
          · exact .inr (.inl (.inl ⟨[], .field k, P, T, n, h, τs', vs, ηs, ζ, φ, T_d, rfl, .base rfl rfl,
              hd, hex⟩))

/-- **The target's dead clause at the reserved-loan stop from a res-good field type** (round m504B;
    round m519A: read off the descent's path component `WDGood_m519A`, at an intact image or below a
    holder, with no exception — the former escape through a constructed value of an existential
    constructor, `Value.ExCtorAlong_m504B`, is gone: Subtype-Cons-Adt asks the constructor to have no
    existentials). -/
theorem ArlEscNX_m504B.clause_m504B {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    {α' : Option Lifetime} {p' c' : BC.Ty} (hG : BC.Ty.ResGood_m504B D Δ Γ t)
    (h : ArlEscNX_m504B D Δ Γ v P A t α' p' c') (hd : BC.LftDead Γ α') :
    BC.Forgettable D Δ Γ ∅ false (.mutBorrow α' p' c') := by
  obtain ⟨-, -, b, f, -, -, -, -, -, hgd⟩ := h
  have hp : BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead Γ g) (.resLoan α' p' c' b f) []
      (.resLoan (BC.LftVar.ofOpt α') p' c' b f) := by
    simpa only [BC.LftVar.monadLift_eq_ofOpt] using
      (BC.Ty.GPath_m256A.nil : BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead Γ g)
        (.resLoan α' p' c' b f) [] (.resLoan α' p' c' b f))
  simpa only [BC.LftVar.monadLift_eq_ofOpt] using (hgd hG).apply hp hd

/-- Proof-only (round m504B): **what is left of the reserved-loan stop at the end node once the
    target's dead clause is read off an endable root** (`E`: the root is an endable entry root of the
    End): the target's reservation lifetime `α'` is live, or the root is not endable. Round m519A: the
    third disjunct (a constructed value of an existential constructor on the site path) is gone
    (`ArlEscNX_m504B.clause_m504B` reads the clause off the path component). -/
def ArlEscNResE_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (E : Prop) : Prop :=
  ∃ (α' : Option Lifetime) (p' c' : BC.Ty), ArlEscNX_m504B D Δ Γ v P A t α' p' c' ∧
    (¬ BC.LftDead Γ α' ∨ ¬ E)

/-- **ENDABLE-RES at the reserved-loan stop** (round m504B): with the field type res-good whenever `E`
    holds, E-ROUTE's residue is `ArlEscNResE_m504B`. -/
theorem ArlEscNRes_m504B.endable_m504B {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    {E : Prop} (h : ArlEscNRes_m504B D Δ Γ v P A t) (hG : E → BC.Ty.ResGood_m504B D Δ Γ t) :
    ArlEscNResE_m504B D Δ Γ v P A t E := by
  obtain ⟨α', p', c', hX, hres⟩ := h
  by_cases hd : BC.LftDead Γ α'
  · by_cases hE : E
    · rcases hres with hl | hncl
      · exact absurd hd hl
      · exact absurd (hX.clause_m504B (hG hE) hd) hncl
    · exact ⟨α', p', c', hX, .inr hE⟩
  · exact ⟨α', p', c', hX, .inl hd⟩

/-- Proof-only (round m504B, P9′): **the residue of the activation-site descent at the reserved
    types** (the row `arlDescent_m140D`'s `hesc`, replacing `Value.ResTyImg_m469B`), by the stop that
    produces it: (1) a reserved type strictly above the end node (a holder of a live reservation
    above the stop, or a RightForget stop strictly above whose peel chain crosses a reserved layer);
    (2) a RightForget stop at the end node (AD-1) whose image carries a reserved type (VML-AT-RES
    needs an exact mutable-loan image); (3) ESC-WRAP's (iii-C) with the reserved type it implies
    (`ArlEscC_m469B.resTyImgAct_m499I`); (4) the reserved-loan stop at the end node left by E-ROUTE
    and ENDABLE-RES (`ArlEscNResE_m504B`: `α'` live, a non-endable root `¬ E`, or a constructed
    value of an existential constructor on the path).
    Round m519A (holder above, m502C's crate KH): (1) is now `ArlAboveRes_m519A` — a forgetting stop
    with a reserved type strictly above that gives neither DEAD-RIGHT-F nor the site's ARL-LIFT, or
    RightForget strictly above the end node with a reserved type strictly above; the reserved-loan stop at
    the end node BELOW A HOLDER goes to E-ROUTE (its residue is (4), whose image may now be a holder),
    and (4) loses its existential-constructor disjunct (the dead clause is read off the descent's path
    component); (5) AD-1 at the end node below a holder (`ArlEscAtH_m519A`). -/
def ArlRowRes_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (E : Prop) : Prop :=
  ArlAboveRes_m519A D Δ Γ v P A t ∨
  (ArlEscAt_m469B D Δ Γ v P A t ∧ Value.ResTyImg_m469B D v t P) ∨
  (ArlEscC_m469B D Δ Γ v P A t ∧ Value.ResTyImg_m469B D v t P) ∨
  ArlEscNResE_m504B D Δ Γ v P A t E ∨
  ArlEscAtH_m519A D Δ Γ v P A t

/-! ### At a live reservation reached by the descent (the RightForget reading of the same node) -/

/-- A live reservation is a reserved loan with `res = true`. -/
theorem Value.IsLiveRes.eq_m504B {N : Value} (h : N.IsLiveRes) :
    ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty),
      N = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l := by
  cases N with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
      cases res with
      | true => exact ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩
      | false => exact h.elim
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResLoan | cyclicResLoan | box | adt
  | bot | fnPtr | ifThenElse => exact h.elim

/-- **A reserved loan forgettable outside an indirection has a dead loan lifetime** (`ForgetHead`'s
    reserved-loan clause). -/
theorem BC.Forgettable.resLoanOut_m504B (hD : D.WellFormed) {Α : BC.LftSet}
    {α β : Option BC.LftVar} {p c f : BC.Ty} (hw : (BC.Ty.resLoan α p c β f).WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α false (.resLoan α p c β f)) :
    BC.LftDead Γ (BC.LftVar.toFree? β) := by
  have hh := h.forgetHead hD hw
  simp only [BC.ForgetHead] at hh
  exact hh.2.1.resolve_left (by simp)

/-- **The descent at a live reservation reached with an intact image** (round m504B): the node's own
    typing inverted (`ArlLeafX_m469B.leaf`) gives the descent state, AD-1 at the node
    (`ArlEscAt_m469B`), or the reserved-loan stop (then E-ROUTE: the descent state or
    `ArlEscNRes_m504B`); a forgetting stop is impossible (the reservation's loan lifetime is live). -/
theorem arlNode_m504B (hD : D.WellFormed) {v : Value} {P : PathElems} {A A' : BC.LftSet}
    {t t' : BC.Ty} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {v_c : Value} {vis : Bool} {τs_l : List BC.Ty}
    (hrc : Read v P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hwN : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC.WellFormed D Δ)
    (hβ : ¬ BC.LftDead Γ β)
    (hsN : BC.SubtypeTF D Δ Γ A' (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC t')
    (hIX : (WDImgI_m469B D v t P t' ∧ v.ResFreeAbove_m469B P) ∨ Value.ResTyAbove_m504B D v t P)
    (hgd : WDGood_m519A D Δ Γ t t')
    (hreb : ∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) :
    ArlGoal_m329A D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l) v P A t ∨
      ArlEscAt_m469B D Δ Γ v P A t ∨ ArlEscAtH_m519A D Δ Γ v P A t ∨
      ArlEscNRes_m504B D Δ Γ v P A t := by
  have hout : ∀ {A₁ : BC.LftSet},
      ¬ BC.Forgettable D Δ Γ A₁ false (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC :=
    fun hf => hβ (by
      simp only [Value.toBC] at hf hwN
      have h := BC.Forgettable.resLoanOut_m504B hD hwN hf
      simpa only [BC.LftVar.toFree?_bind_free] using h)
  rcases ArlLeafX_m469B.leaf (sizeOf t' + 1) A' t' (Nat.lt_succ_self _) hsN with
    ⟨Αn, e, hg, hf, hreb₀⟩ | ⟨A₁, t₁, hs₁, hpe, hreb₁, hrule⟩
  · exact .inl ⟨Αn, e, hg, hf, fun u v' hu hw => hreb u v' (hreb₀ u u hu (.base rfl rfl)) hw⟩
  · rcases hrule with ⟨τ_b, rfl, hf, -, -⟩ | ⟨a, τ_p', τ_c', rfl, -, hf, -, -⟩ |
        ⟨a, τ', rfl, -, hf, -⟩ | ⟨a, τ', hd, rfl, hk, hf⟩ | ⟨-, a, b, p, c, f, rfl, hrs⟩
    · exact absurd hf hout
    · exact absurd hf hout
    · exact absurd hf hout
    · rcases hIX with ⟨hI, hrf⟩ | hab
      · exact .inr (.inl ⟨_, A₁, a, τ', hrc, hs₁, fun x v' hx hw => hreb x v' (hreb₁ x hx) hw, hd,
          hk, hf, hI.peel_m469B hpe, hrf⟩)
      · exact .inr (.inr (.inl ⟨_, A₁, a, τ', hrc, hs₁, fun x v' hx hw => hreb x v' (hreb₁ x hx) hw,
          hd, hk, hf, hab⟩))
    · /- round m519A: at an intact image or below a holder, with the path component -/
      have hIX' : (WDImgI_m469B D v t P (.resLoan a p c b f) ∧ v.ResFreeAbove_m469B P) ∨
          Value.ResTyAbove_m504B D v t P :=
        hIX.imp_left fun ⟨hI, hrf⟩ => ⟨hI.peel_m469B hpe, hrf⟩
      rcases ArlEscN_m504B.eroute_m504B hD hrc hwN ⟨_, A₁, a, b, p, c, f, hrc, hs₁,
          fun x v' hx hw => hreb x v' (hreb₁ x hx) hw, hrs, hIX',
          hgd.trans_m519A (.step_m519A hpe.gpath_m504B)⟩ with hg | hNR
      · exact .inl hg
      · exact .inr (.inr (.inr hNR))

/-- Proof-only (round m504B): **the reserved-type residue (d) of RF-DESC** (`RfDescRes_m504B`'s last
    disjunct, replacing `Value.ResTyImg_m469B`), by the stop that produces it: (1) a reserved type
    strictly above the RightForget node `N`; (2) ESC-WRAP's (iii-C) with its reserved type; (3) no live
    mutable-loan image at the site, with its reserved type (`Value.noSiteMutRes_m499I`); (4) the node
    reached with an intact image, `N` NOT a live reservation, a reserved type in its image and no exact
    self-typed VML leaf; (5) at a live reservation `N`: AD-1 at the node with a reserved type in the
    image, or the reserved-loan stop left by E-ROUTE and ENDABLE-RES (`ArlEscNResE_m504B`).
    Round m519A (holder above): (1) is now (1a) a stop with a reserved type strictly above
    (`ArlAboveRes_m519A`) or (1b) the node `N` reached below a holder, `N` NOT a live reservation (a
    live one is inverted as in (5): the descent state, E-ROUTE through the holder, or AD-1 below the
    holder, (7) `ArlEscAtH_m519A`). -/
def RfResD_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (N : Value) (E : Prop) : Prop :=
  ArlAboveRes_m519A D Δ Γ v P A t ∨
  (Value.ResTyAbove_m504B D v t P ∧ ¬ N.IsLiveRes ∧
    ∃ (t' : BC.Ty) (A' : BC.LftSet), BC.SubtypeTF D Δ Γ A' N.toBC t' ∧ WDGood_m519A D Δ Γ t t' ∧
      ∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' → BC.SubtypeTF D Δ Γ A v'.toBC t) ∨
  (ArlEscC_m469B D Δ Γ v P A t ∧ Value.ResTyImg_m469B D v t P) ∨
  ((¬ ∃ (ρ' : Lifetime) (τ' : BC.Ty), BC.LftLive Γ ρ' ∧
      Value.StructAtD D true v t P (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ')) ∧
    Value.ResTyImg_m469B D v t P) ∨
  ((∃ (t' : BC.Ty) (A' : BC.LftSet), BC.SubtypeTF D Δ Γ A' N.toBC t' ∧
      WDImgI_m469B D v t P t' ∧ v.ResFreeAbove_m469B P ∧ ¬ RfLeafX_m404B D Δ Γ v t P N A' t') ∧
    ¬ N.IsLiveRes ∧ Value.ResTyImg_m469B D v t P) ∨
  (ArlEscAt_m469B D Δ Γ v P A t ∧ Value.ResTyImg_m469B D v t P) ∨
  ArlEscNResE_m504B D Δ Γ v P A t E ∨
  ArlEscAtH_m519A D Δ Γ v P A t

/-- Proof-only (round m504B): **the residue of RF-DESC** at a RightForget site `N` read at `P` in the
    field `v` typed `v ≤ t` at `A` (replaces m469B's `RfDescRes_m469B`, deleted from
    `Cleanup/WalkDescX469.lean`; history: m469B R4d (a)–(d), m497B (a) `¬ RfLeaf_m404B`, m501B (b) and
    (c)(ii) reduced to (d)): (a) the field's own descent reaches `N`, NOT a live reservation (round
    m504B: at a live reservation the node's own typing gives a step or (d), `arlNode_m504B`), with an
    intact image and no live reservation above, and no live mutable-loan layer of its target has a
    self-typed VML that re-checks; (c) a forgetting stop whose forgettability does not reach `N` inside
    an indirection (`RfSiteResF_m501B`; round m519A: only off a non-empty value-level loan path or with
    a reserved image at the site, `RfSiteResL_m519A`); (d) `RfResD_m504B` (round m504B, was
    `Value.ResTyImg_m469B`). -/
def RfDescRes_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (N : Value) (E : Prop) : Prop :=
  ((∃ (t' : BC.Ty) (A' : BC.LftSet), BC.SubtypeTF D Δ Γ A' N.toBC t' ∧
      WDImgI_m469B D v t P t' ∧ v.ResFreeAbove_m469B P ∧
      (∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' →
        BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
      ¬ RfLeaf_m404B D Δ Γ N A' t') ∧ ¬ N.IsLiveRes) ∨
  RfSiteResL_m519A D Δ Γ v P A t N ∨ RfResD_m504B D Δ Γ v P A t N E

end BorrowCheck.LLBCA
