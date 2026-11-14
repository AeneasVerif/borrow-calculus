module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlacePrefixComparison

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Continue the ORIGINAL ADT evaluation from the shared loan supplied by the
    source invariant, its link read in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem PlaceEval.shared_link_suffix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω : Env} {allow : Bool}
    {pre π : Path} {ℓ : LoanId} {Q : Projs} {α₀ : Lifetime}
    {initial current : BC.Ty} {α : Option Lifetime}
    {T : String} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {values : List Value}
    (hwf : Env.WellFormed D Δ Γ Ω allow) {Γ' : BC.LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    (hr : EnvRead Ω pre (.shrBorrow ℓ α₀ initial α current))
    (hp : PlaceEval Γp Ω pre (.shrBorrow ℓ α₀ initial α current)
      (.deref :: Q) .immut (.adt T c cons αs τs values ηs ζ φ) π) :
    ∃ π_l vis β loan,
      EnvRead Ω π_l (.shrLoan vis ℓ β loan) ∧ BC.LftLe Γ' (some α₀) β ∧
      SharedSubtypeVT D Δ Γ' loan initial ∧
      PlaceEval Γp Ω (π_l ++ [PathElem.loan]) loan Q .immut
        (.adt T c cons αs τs values ηs ζ φ) π := by
  obtain ⟨π_l, vis, β, loan, hloan, hle, hs⟩ := hwf.sbToSl_le hcl hr
  cases hp with
  | ifThenElse hv => cases hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefShrBorrow hv hl hk hp =>
      cases hv
      cases hwf.slUnique hloan hl
      cases hloan.det hl
      exact ⟨π_l, vis, β, loan, hloan, hle, hs, hp⟩
  | base hQ hout => cases hQ
  | derefBox hv hP hp | derefMutBorrow hv hP hk hp | derefPinnedMutBorrow hv hP hk hp
  | derefMutBorrowDerefCapa hv hP hk hle hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp => cases hv

theorem MatchPreparation.read_placeEval
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (h : MatchPreparation D Δ Γ Ω Ω')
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
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {initial current : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ initial α current)) :
    ∃ initial' current', EnvRead Ω' π (.shrBorrow ℓ α₀ initial' α current') ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) initial' initial ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) current' current := by
  induction h generalizing initial current with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      obtain ⟨initial', rfl, hi⟩ := hv.invert
      exact ⟨initial', current, hr', hi, .refl⟩
  | cyclic h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      obtain ⟨current', rfl, hc⟩ := hv.invert
      exact ⟨initial, current', hr', .refl, hc⟩
  | @trans source target middle h₁ h₂ ih₁ ih₂ =>
      have hi₁ := h₁.refinement.preserves hinv
      obtain ⟨i₁, c₁, hr₁, hb₁, hc₁⟩ := ih₁ hinv hr
      obtain ⟨i₂, c₂, hr₂, hb₂, hc₂⟩ := ih₂ hi₁ hr₁
      rw [h₁.refinement.hctx_eq hinv.core.wellFormedAndLive.declsWf] at hb₂ hc₂
      exact ⟨i₂, c₂, hr₂, BC.SubtypeM.trans hb₂ hb₁,
        BC.SubtypeM.trans hc₂ hc₁⟩

theorem MatchPreparation.shared_prefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_l π_p : Path} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {loan child w : Value} {P : Projs} {k : Capa}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hl : EnvRead Ω π_l (.shrLoan vis ℓ β loan))
    (hp : PlaceEval Γ Ω (π_l ++ [PathElem.loan]) loan P k child π_p)
    (hr : EnvRead Ω' π_p w) :
    ∃ vis' loan', EnvRead Ω' π_l (.shrLoan vis' ℓ β loan') ∧
      PlaceEval Γ Ω' (π_l ++ [PathElem.loan]) loan' P k w π_p := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w) (he : ∃ vis c, v = .shrLoan vis ℓ β c) :
      ∃ vis c, w = .shrLoan vis ℓ β c := by
    obtain ⟨vis, c, rfl⟩ := he
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨vis, c', rfl⟩
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w) (he : ∃ vis c, v = .shrLoan vis ℓ β c) :
      ∃ vis c, w = .shrLoan vis ℓ β c := by
    obtain ⟨vis, c, rfl⟩ := he
    obtain ⟨vis', c', rfl, -, hc⟩ := h.invert
    exact ⟨vis', c', rfl⟩
  obtain ⟨root, hroot, vis', loan', rfl⟩ := h.read_property hi hc hl ⟨vis, loan, rfl⟩
  have hloan := hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))
  obtain ⟨v', out', hr', hp'⟩ :=
    h.read_placeEval (hl.append (Read.shrLoan rfl rfl (.base rfl rfl))) hp
  cases hloan.det hr'
  cases (hp'.read_endpoint hloan).det hr
  exact ⟨vis', loan', hroot, hp'⟩

end BorrowCheck.LLBCA

end
