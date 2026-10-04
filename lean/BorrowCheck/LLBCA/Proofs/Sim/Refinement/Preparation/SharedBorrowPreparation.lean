module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlacePrefixComparison

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.read_endpoint
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω pre v P k out π) (hr : EnvRead Ω pre v) :
    EnvRead Ω π out := by
  induction hp with
  | ifThenElse hv hp ih =>
      exact ih (hr.append (.ifThenElse hv rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hp ih =>
      exact ih (hr.append (.resLoan hv rfl (.base rfl rfl)))
  | enterActivatedResLoan hv hp ih =>
      exact ih (hr.append (.activatedResLoan hv rfl (.base rfl rfl)))
  | enterActivatedResBorrow hv hp ih =>
      exact ih (hr.append (.activatedResBorrow hv rfl (.base rfl rfl)))
  | cyclicResBorrow hv hP hk hl hp ih =>
      exact ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | base hP hv => cases hv; exact hr
  | derefBox hv hP hp ih =>
      exact ih (hr.append (Read.derefBox hv rfl (.base rfl rfl)))
  | derefMutBorrow hv hP hk hp ih | derefMutBorrowDerefCapa hv hP hk hle hp ih =>
      exact ih (hr.append (Read.derefMutBorrow hv rfl (.base rfl rfl)))
  | derefShrBorrow hv hl hP hk hp ih =>
      exact ih (hl.append (Read.shrLoan rfl rfl (.base rfl rfl)))
  | enterDeadMutBorrow hv hk hp ih =>
      exact ih (hr.append (Read.deadMutBorrow hv rfl (.base rfl rfl)))
  | enterDeadShrBorrow hv hk hp ih =>
      exact ih (hr.append (Read.deadShrBorrow hv rfl (.base rfl rfl)))
  | enterSharedLoan hv hk hp ih =>
      exact ih (hr.append (Read.shrLoan hv rfl (.base rfl rfl)))
  | enterVirtualMutLoan hv hk hp ih =>
      exact ih (hr.append (Read.virtualMutLoan hv rfl (.base rfl rfl)))
  | enterFakeMutLoan hv hp ih =>
      exact ih (hr.append (Read.fakeMutLoan hv rfl (.base rfl rfl)))
  | cyclicMutLoan hv hb hp ih =>
      exact ih (hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | enterVirtualBottom hv hp ih =>
      exact ih (hr.append (Read.bot hv rfl (.base rfl rfl)))
  | fieldTuple hv hi hP hp ih =>
      exact ih (hr.append (Read.fieldTuple hv hi rfl (.base rfl rfl)))
  | fieldAdt hv hi hP hp ih =>
      exact ih (hr.append (Read.fieldAdt hv hi rfl (.base rfl rfl)))

/-- Continue the ORIGINAL ADT evaluation after the particular prefix supplied
    by the source invariant. The prefix need not stop at a runtime head. -/
theorem PlaceEval.shared_link_suffix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {pre π : Path} {ℓ : LoanId} {P Q : Projs} {α₀ : Lifetime}
    {initial current : BC.Value} {α : Option Lifetime}
    {T : String} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    (hwf : Env.WellFormed D Δ Γ S Ω allow)
    (hr : EnvRead Ω pre (.shrBorrow ℓ P α₀ initial α current))
    (hp : PlaceEval Γ Ω pre (.shrBorrow ℓ P α₀ initial α current)
      (.deref :: Q) .immut (.adt T c cons αs τs values) π) :
    ∃ π_l π_p vis β loan child,
      EnvRead Ω π_l (.shrLoan vis ℓ β loan) ∧ BC.LftLe Γ (some α₀) β ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) loan P (.deref α₀) child π_p ∧
      EnvRead Ω π_p child ∧ SharedSubtypeVT D Δ Γ S child initial ∧
      PlaceEval Γ Ω π_p child Q .immut (.adt T c cons αs τs values) π := by
  obtain ⟨π_l, π_p, vis, β, loan, child, hloan, hle, hpref, hs⟩ := hwf.sbToSl hr
  have hchild := hpref.read_endpoint (hloan.append (Read.shrLoan rfl rfl (.base rfl rfl)))
  have hfull :
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) loan (P ++ Q) .immut
        (.adt T c cons αs τs values) π := by
    cases hp with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | derefShrBorrow hv hl hP hk hp =>
        cases hv
        cases hP
        cases hwf.slUnique hloan hl
        cases hloan.det hl
        exact hp
    | base hQ hout => cases hQ
    | derefBox hv hP hp | derefMutBorrow hv hP hk hp
    | derefMutBorrowDerefCapa hv hP hk hle hp
    | enterDeadMutBorrow hv hk hp | enterDeadShrBorrow hv hk hp
    | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
    | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
    | enterVirtualBottom hv hp | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp => cases hv
  exact ⟨π_l, π_p, vis, β, loan, child, hloan, hle, hpref, hchild, hs,
    hpref.adt_suffix hwf hfull⟩

theorem MatchPreparation.read_placeEval
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hr : EnvRead Ω pre v) (hp : PlaceEval Γ Ω pre v P k out π) :
    ∃ w out', EnvRead Ω' pre w ∧ PlaceEval Γ Ω' pre w P k out' π := by
  induction h generalizing v out with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      obtain ⟨out', hp', hout⟩ := h.views.placeEval hv hp
      exact ⟨w, out', hr', hp'⟩
  | cyclic h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      obtain ⟨out', hp', hout⟩ := h.views.placeEval hv hp
      exact ⟨w, out', hr', hp'⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨w, out₁, hr₁, hp₁⟩ := ih₁ hr hp
      exact ih₂ hr₁ hp₁

/-- General retained-read transport keeps both lifetimes and pointer metadata,
    but only bounds the initial and current TYPES. Current equality requires
    the separate accessible-spine argument. -/
theorem MatchPreparation.read_sharedBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {α : Option Lifetime}
    {initial current : BC.Value}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω π (.shrBorrow ℓ P α₀ initial α current)) :
    ∃ initial' current', EnvRead Ω' π (.shrBorrow ℓ P α₀ initial' α current') ∧
      ResolvedSharedSubtype D Δ.toBC Γ S initial' initial ∧
      BC.SharedSubtype D Δ.toBC Γ current' current := by
  induction h generalizing initial current with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      obtain ⟨initial', rfl, hi⟩ := hv.invert
      exact ⟨initial', current, hr', hi, .refl rfl⟩
  | cyclic h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      obtain ⟨current', rfl, hc⟩ := hv.invert
      exact ⟨initial, current', hr', BC.SharedSubtype.refl rfl, hc⟩
  | @trans source target middle h₁ h₂ ih₁ ih₂ =>
      have hi₁ := h₁.refinement.preserves hinv
      obtain ⟨i₁, c₁, hr₁, hb₁, hc₁⟩ := ih₁ hinv hr
      obtain ⟨i₂, c₂, hr₂, hb₂, hc₂⟩ := ih₂ hi₁ hr₁
      have hi₂ := h₂.refinement.preserves hi₁
      have hwf : Env.WellFormedAndLive D Δ Γ S target := by
        simpa only [Env.consAnonList_nil] using hi₂.core.wellFormedAndLive
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr₂
      exact ⟨i₂, c₂, hr₂,
        BC.SharedSubtype.trans hwf.declsWf (S.wellFormed_resolve hwf.declsWf hw.2.2.1) hb₂ hb₁,
        BC.SharedSubtype.trans hwf.declsWf hw.2.2.2 hc₂ hc₁⟩

theorem MatchPreparation.shared_prefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_l π_p : Path} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {loan child w : Value} {P : Projs} {k : Capa}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hl : EnvRead Ω π_l (.shrLoan vis ℓ β loan))
    (hp : PlaceEval Γ Ω (π_l ++ [PathElem.loan]) loan P k child π_p)
    (hr : EnvRead Ω' π_p w) :
    ∃ loan', EnvRead Ω' π_l (.shrLoan vis ℓ β loan') ∧
      PlaceEval Γ Ω' (π_l ++ [PathElem.loan]) loan' P k w π_p := by
  have hi {v w} (h : InitialViews D Δ Γ S v w) (he : ∃ c, v = .shrLoan vis ℓ β c) :
      ∃ c, w = .shrLoan vis ℓ β c := by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  have hc {v w} (h : CyclicRepr D Δ Γ v w) (he : ∃ c, v = .shrLoan vis ℓ β c) :
      ∃ c, w = .shrLoan vis ℓ β c := by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  obtain ⟨root, hroot, loan', rfl⟩ := h.read_property hi hc hl ⟨loan, rfl⟩
  have hloan := hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))
  obtain ⟨v', out', hr', hp'⟩ :=
    h.read_placeEval (hl.append (Read.shrLoan rfl rfl (.base rfl rfl))) hp
  cases hloan.det hr'
  cases (hp'.read_endpoint hloan).det hr
  exact ⟨loan', hroot, hp'⟩

end BorrowCheck.LLBCA

end
