module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDescX469

/-!
# A realizable site below a live reservation reads a reserved type (round m499I, P-SR)

`reports/bc3-wI-m499.md` cp. 1–2 (investigator m499I). Ported verbatim from the scratch
`bcsr-par/w4/lean/BorrowCheck/LLBCA/Proofs/Tests/M499ISiteResScratch.lean` by round m501B
(`reports/bc3-wB-m501.md`, P-SR). LEMMA A (`Value.StructAtD.throughRes_m499I`): a landing image of
`τ` at a path crossing a live reservation's `.loan` is `⊥`, or some image of `τ` at the reservation is
a reserved-loan type. Consequences: ESC-WRAP's (iii-C) (`ArlEscC_m469B`) at an activation site (AD-2)
or a RightForget site (RF-b) gives `Value.ResTyImg_m469B` (AD-3 / RF-d); RF-c's second disjunct
likewise (`Value.noSiteMutRes_m499I`). Proof-only; no rule, invariant or simulation definition changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA


variable {D : BC.DeclCtx}

/-- A landing image at `[]` of a reserved type at a value holding a live reservation is a
    target-side peel. -/
theorem Value.StructAtD.nilRes_m499I {v : Value} (hv : v.HoldsLiveRes) :
    ∀ {τ : BC.Ty} {P : PathElems} {Y : BC.Ty}, Value.StructAtD D true v τ P Y → P = [] →
      BC.Ty.IsResTy_m469B Y → BC.Ty.TPeel_m404B τ Y := by
  intro τ P Y h
  induction h with
  | nil => intro _ _; exact .refl
  | tyIte _ _ _ _ _ => intro _ hY; exact hY.elim
  | botBelow _ => intro _ hY; exact hY.elim
  | tyMutLoan _ _ ih => intro hP hY; exact .mutLoan (ih hv hP hY)
  | tyShrLoan _ _ ih => intro hP hY; exact .shrLoan (ih hv hP hY)
  | tyMutLoanE _ ih => intro hP hY; exact .mutLoan (ih hv hP hY)
  | tyShrLoanE _ ih => intro hP hY; exact .shrLoan (ih hv hP hY)
  | tyResLoan _ hn _ _ => exact absurd hv hn
  | resLoanCur _ _ _ => intro hP; cases hP
  | ite _ _ => intro hP; cases hP
  | vIte _ _ => intro hP; cases hP
  | vLoan _ _ _ _ _ => intro hP; cases hP
  | box _ _ => intro hP; cases hP
  | mutBorrow _ _ => intro hP; cases hP
  | resBorrow _ _ _ => intro hP; cases hP
  | tuple _ _ _ _ => intro hP; cases hP
  | cons _ _ _ _ => intro hP; cases hP
  | variants hltV hnV _ _ _ _ => intro hP; cases hP
  | vField hltV _ _ _ _ => intro hP; cases hP
  | adt _ _ _ _ _ => intro hP; cases hP

/-- **LEMMA A** (round m499I): a landing image of `τ` at a path crossing the `.loan` of a live
    reservation `u` (read at `P_u`) is a `⊥` type, or some landing image of `τ` at `P_u` is a
    reserved-loan type. `vLoan` never passes a live reservation and `tyResLoan` never peels at a
    value holding one, so the only non-`⊥` passage is `resLoanCur`, at a reserved-loan type. -/
theorem Value.StructAtD.throughRes_m499I :
    ∀ {v : Value} {τ : BC.Ty} {P : PathElems} {X : BC.Ty},
      Value.StructAtD D true v τ P X →
      ∀ {P_u R₂ : PathElems} {u : Value}, P = P_u ++ .loan :: R₂ → Read v P_u u →
        u.IsLiveRes →
        (∃ A, X = .bot A) ∨
          ∃ (a b : Option BC.LftVar) (p c f : BC.Ty),
            Value.StructAtD D true v τ P_u (.resLoan a p c b f) := by
  intro v τ P X h
  induction h with
  | nil =>
      intro P_u R₂ u hP _ _
      simp at hP
  | tyIte _ _ _ _ _ => intro _ _ _ _ _ _; exact .inl ⟨_, rfl⟩
  | botBelow _ => intro _ _ _ _ _ _; exact .inl ⟨_, rfl⟩
  | tyMutLoan hlt _ ih =>
      intro P_u R₂ u hP hr hu
      rcases ih hP hr hu with hb | ⟨a, b, p, c, f, hs⟩
      · exact .inl hb
      · exact .inr ⟨a, b, p, c, f, .tyMutLoan hlt hs⟩
  | tyShrLoan hlt _ ih =>
      intro P_u R₂ u hP hr hu
      rcases ih hP hr hu with hb | ⟨a, b, p, c, f, hs⟩
      · exact .inl hb
      · exact .inr ⟨a, b, p, c, f, .tyShrLoan hlt hs⟩
  | tyMutLoanE _ ih =>
      intro P_u R₂ u hP hr hu
      rcases ih hP hr hu with hb | ⟨a, b, p, c, f, hs⟩
      · exact .inl hb
      · exact .inr ⟨a, b, p, c, f, .tyMutLoanE hs⟩
  | tyShrLoanE _ ih =>
      intro P_u R₂ u hP hr hu
      rcases ih hP hr hu with hb | ⟨a, b, p, c, f, hs⟩
      · exact .inl hb
      · exact .inr ⟨a, b, p, c, f, .tyShrLoanE hs⟩
  | tyResLoan hlt hn _ ih =>
      intro P_u R₂ u hP hr hu
      rcases ih hP hr hu with hb | ⟨a, b, p, c, f, hs⟩
      · exact .inl hb
      · exact .inr ⟨a, b, p, c, f, .tyResLoan hlt hn hs⟩
  | resLoanCur hlt _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil => exact .inr ⟨_, _, _, _, _, .nil⟩
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .resLoanCur hlt hs⟩
  | ite _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .ite hs⟩
  | vIte _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .vIte hs⟩
  | vLoan hch hfs hn _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact absurd hu hn
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          rw [hch] at hc
          cases hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .vLoan hch hfs hn hs⟩
  | box _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .box hs⟩
  | mutBorrow _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .mutBorrow hs⟩
  | resBorrow hlt _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .resBorrow hlt hs⟩
  | tuple hw hτ _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hw] at hc
          cases hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .tuple hw hτ hs⟩
  | cons hw hυ _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hw] at hc
          cases hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .cons hw hυ hs⟩
  | variants hltV hnV hw hυ _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hw] at hc
          cases hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .variants hltV hnV hw hυ hs⟩
  | vField hltV hw hυ _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hw] at hc
          cases hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .vField hltV hw hυ hs⟩
  | adt hT hw hτ _ ih =>
      intro P_u R₂ u hP hr hu
      cases P_u with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact hu.elim
      | cons e P_u' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hw] at hc
          cases hc
          rcases ih rfl hr' hu with hb | ⟨a, b, p, c, f, hs⟩
          · exact .inl hb
          · exact .inr ⟨a, b, p, c, f, .adt hT hw hτ hs⟩

/-- A reserved-loan landing image at `P_u` (the reservation's path) is the reserved-type residue. -/
theorem Value.ResTyImg_m499I.of_resImg {v u : Value} {t : BC.Ty} {P_u S : PathElems}
    (hr : Read v P_u u) (hu : u.IsLiveRes) {a b : Option BC.LftVar} {p c f : BC.Ty}
    (hs : Value.StructAtD D true v t P_u (.resLoan a p c b f)) :
    Value.ResTyImg_m469B D v t (P_u ++ S) := by
  refine ⟨P_u, S, .resLoan a p c b f, rfl, ⟨fun hP => ?_, fun _ => ⟨_, hs, .refl⟩⟩, trivial⟩
  subst hP
  cases Read.det hr (.base rfl rfl)
  exact Value.StructAtD.nilRes_m499I hu.holds hs rfl trivial

/-- **A realizable site below a live reservation reads a reserved type** (round m499I): at a site
    path crossing the `.loan` of a live reservation `u`, a trans-free typing of a mutable loan at a
    live lifetime by a landing image of the field type gives `Value.ResTyImg_m469B`. Through
    `Value.StructAtD.siteMut_m438B`: a live mutable-loan image is not `⊥`, hence (LEMMA A) passes a
    reserved-loan image at `u`; a reserved-loan image at the site is the residue itself; a
    forgettable-outside mutable loan has a dead lifetime (`BC.Forgettable.mutLoan_dead`). -/
theorem Value.siteBelowRes_m499I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {v u : Value} {t : BC.Ty} {P_u R₂ : PathElems} (hr : Read v P_u u) (hu : u.IsLiveRes)
    {ρ : Lifetime} {σ τQ : BC.Ty} {ΑQ : BC.LftSet} (hρ : BC.LftLive Γ ρ)
    (hwσ : σ.WellFormed D Δ)
    (hS : Value.StructAtD D true v t (P_u ++ .loan :: R₂) τQ)
    (h : BC.SubtypeTF D Δ Γ ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ) :
    Value.ResTyImg_m469B D v t (P_u ++ .loan :: R₂) := by
  rcases Value.StructAtD.siteMut_m438B hρ (sizeOf τQ + 1) (Nat.lt_succ_self _) hS h with
    ⟨ρ', τ', -, hS'⟩ | ⟨Α', Y, hY, ⟨a, b, p, c, f, rfl⟩ | hf⟩
  · rcases Value.StructAtD.throughRes_m499I hS' rfl hr hu with ⟨A, hA⟩ | ⟨a, b, p, c, f, hs⟩
    · cases hA
    · exact Value.ResTyImg_m499I.of_resImg hr hu hs
  · refine ⟨P_u ++ .loan :: R₂, [], .resLoan a p c b f, by simp, ⟨fun hP => ?_, fun _ =>
      ⟨_, hY, .refl⟩⟩, trivial⟩
    simp at hP
  · have hd : BC.LftDead Γ (some ρ) :=
      BC.Forgettable.mutLoan_dead (β := some ρ) (τ := σ) hD
        (by rw [BC.Ty.WellFormed.mutLoan_iff]; exact ⟨hwσ, by simp [BC.LftVar.ClosedIn]⟩) hf
    exact absurd hρ (BC.LftDead.not_liveOpt_m438B hd)

/-- **AD-2 / RF-b reduce to the reserved-type residue** (round m499I): ESC-WRAP's (iii-C) at a site
    path `P` (the site lies in the content of the crossed live reservation `u`), with the site's
    trans-free typing of a mutable loan at a live lifetime by a landing image of the declared field
    type at `P`, is `Value.ResTyImg_m469B` at `P`. -/
theorem ArlEscC_m469B.resTyImg_m499I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (hC : ArlEscC_m469B D Δ Γ v P A t)
    {ρ : Lifetime} {σ τQ : BC.Ty} {ΑQ : BC.LftSet} (hρ : BC.LftLive Γ ρ)
    (hwσ : σ.WellFormed D Δ) (hS : Value.StructAtD D true v t P τQ)
    (h : BC.SubtypeTF D Δ Γ ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ) :
    Value.ResTyImg_m469B D v t P := by
  obtain ⟨P₁, R₁, R₂, N, u, -, -, rfl, hrN, -, -, -, -, -, -, hrU, hu, -, -⟩ := hC
  have hr : Read v (P₁ ++ R₁) u := hrN.append hrU
  have he : P₁ ++ (R₁ ++ .loan :: R₂) = (P₁ ++ R₁) ++ .loan :: R₂ := by simp
  rw [he] at hS ⊢
  exact Value.siteBelowRes_m499I hD hr hu hρ hwσ hS h

/-- **AD-2 at an activation site** (round m499I): the activation site's own data (`Value.SiteActB_m469B`
    at the declared field type), with the reservation's loan view live and its latest future well
    formed (both from the reservation's well-formedness and validity at a walk state), turns
    ESC-WRAP's (iii-C) into the reserved-type residue. -/
theorem ArlEscC_m469B.resTyImgAct_m499I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (hC : ArlEscC_m469B D Δ Γ v P A t) (hsa : Value.SiteActB_m469B D Δ Γ v t P)
    (hlv : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value)
      (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty),
      Read v P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) →
      (∃ b, β = some b ∧ BC.LftLive Γ b) ∧ (latestFuture τ_f τs_l).WellFormed D Δ) :
    Value.ResTyImg_m469B D v t P := by
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, hS, hrc, -, -, hsub⟩ := hsa
  obtain ⟨⟨b, rfl, hb⟩, hwF⟩ := hlv ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l hrc
  exact hC.resTyImg_m499I hD hb hwF hS (by simpa [BC.LftVar.monadLift_eq_ofOpt] using hsub)

/-- **RF-c's second disjunct reduces to the reserved-type residue** (round m499I): at a realizable
    RightForget site of the declared field type with no live mutable-loan image at the site path,
    some image there is a reserved-loan type. -/
theorem Value.noSiteMutRes_m499I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {v : Value} {t : BC.Ty} {P : PathElems} (hPn : P ≠ [])
    {ρ : Lifetime} {σ τQ : BC.Ty} {ΑQ : BC.LftSet} (hρ : BC.LftLive Γ ρ)
    (hwσ : σ.WellFormed D Δ) (hS : Value.StructAtD D true v t P τQ)
    (h : BC.SubtypeTF D Δ Γ ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ)
    (hno : ¬ ∃ (ρ' : Lifetime) (τ' : BC.Ty), BC.LftLive Γ ρ' ∧
      Value.StructAtD D true v t P (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ')) :
    Value.ResTyImg_m469B D v t P := by
  obtain ⟨Α', Y, hY, ⟨a, b, p, c, f, rfl⟩ | hf⟩ :=
    Value.StructAtD.noSiteMut_m438B hρ hS h hno
  · exact ⟨P, [], .resLoan a p c b f, by simp, ⟨fun hP => absurd hP hPn, fun _ =>
      ⟨_, hY, .refl⟩⟩, trivial⟩
  · have hd : BC.LftDead Γ (some ρ) :=
      BC.Forgettable.mutLoan_dead (β := some ρ) (τ := σ) hD
        (by rw [BC.Ty.WellFormed.mutLoan_iff]; exact ⟨hwσ, by simp [BC.LftVar.ClosedIn]⟩) hf
    exact absurd hρ (BC.LftDead.not_liveOpt_m438B hd)

/-- (round m501B, P-SR) **The typing anchor of a fold field is the declared field type**: an anchor
    at `Qf ++ [field k]` with the folded ADT read at `Qf` types the field by
    `(T_d.fieldTypesExists n αs τs (ηs.map some))[k]` (the other two anchor kinds end in `.loan`). -/
theorem Value.TypeAnchor.fieldTy_m501B {root v : Value} {Qf : PathElems} {k : Nat} {τ : BC.Ty}
    (ha : root.TypeAnchor D (Qf ++ [.field k]) v τ) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Qf (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    τ = (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨Q₀, -, -, ⟨k₁, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, T_d₁, hQ, hr, hT₁, hget⟩ |
      ⟨-, -, -, -, -, hQ, -⟩ | ⟨-, -, -, -, -, -, hQ, -⟩⟩ := ha
  · obtain ⟨rfl, hk⟩ := List.append_inj' hQ rfl
    simp only [List.cons.injEq, PathElem.field.injEq, and_true] at hk
    subst hk
    cases Read.det hrK hr
    cases hT.unique hT₁
    exact ((List.getElem?_eq_some_iff.mp hget).2).symm
  · have h := congrArg List.getLast? hQ
    simp at h
  · have h := congrArg List.getLast? hQ
    simp at h

end BorrowCheck.LLBCA

end
