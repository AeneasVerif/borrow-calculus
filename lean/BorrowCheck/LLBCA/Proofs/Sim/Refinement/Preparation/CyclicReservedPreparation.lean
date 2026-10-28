module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicBaseRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedCyclicAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorReflection

@[expose] public section

namespace BorrowCheck.LLBCA

theorem MatchPreparation.read_crl
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {pre : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {future : BC.Value} {suffix : List BC.Value} {current : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω pre (.cyclicResLoan vis ℓ Α_c b₀ β future suffix current)) :
    ∃ suffix' w, EnvRead Ω' pre (.cyclicResLoan vis ℓ Α_c b₀ β future suffix' w) := by
  have hi {v w} (h : InitialViews D Δ Γ v w)
      (hp : ∃ ts c, v = .cyclicResLoan vis ℓ Α_c b₀ β future ts c) :
      ∃ ts c, w = .cyclicResLoan vis ℓ Α_c b₀ β future ts c := by
    obtain ⟨ts, c, rfl⟩ := hp
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact ⟨ts, d, rfl⟩
  have hc {v w} (h : CyclicRepr D Δ Γ v w)
      (hp : ∃ ts c, v = .cyclicResLoan vis ℓ Α_c b₀ β future ts c) :
      ∃ ts c, w = .cyclicResLoan vis ℓ Α_c b₀ β future ts c := by
    obtain ⟨ts, c, rfl⟩ := hp
    obtain ⟨d, ts', rfl, -, hd⟩ := h.invert
    exact ⟨ts', d, rfl⟩
  obtain ⟨w, hr', ts, c, rfl⟩ := h.read_property hi hc hr ⟨suffix, current, rfl⟩
  exact ⟨ts, c, hr'⟩

theorem MatchPreparation.read_crb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {pre : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future initial : BC.Value} {suffix : List BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future initial suffix)) :
    ∃ initial' suffix', EnvRead Ω' pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future initial' suffix') ∧
      BC.Subtype D Δ.toBC Γ ∅ initial' initial := by
  induction h generalizing initial suffix with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      rw [hv.invert] at hr'
      exact ⟨initial, suffix, hr', .refl rfl⟩
  | cyclic h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      obtain ⟨p', ts', rfl, hp, hviews⟩ := hv.invert
      exact ⟨p', ts', hr', hp⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨p₀, ts₀, hr₀, hp₀⟩ := ih₀ hinv hr
      obtain ⟨p₁, ts₁, hr₁, hp₁⟩ := ih₁ (h₀.refinement.preserves hinv) hr₀
      exact ⟨p₁, ts₁, hr₁, .trans hp₁ hp₀⟩

theorem EnvRead.cyclicSnapshot_crl_current
    {Ω : Env} {pre : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {future : BC.Value} {suffix : List BC.Value} {current : Value}
    (hr : EnvRead Ω pre (.cyclicResLoan vis ℓ Α_c b₀ β future suffix current))
    (bases : SnapTable) :
    EnvRead (Ω.cyclicSnapshot bases) (pre ++ [PathElem.loan])
      (current.cyclicSnapshot bases true Α_c) := by
  obtain ⟨r', hr', hstar⟩ := hr.cyclicSnapshot bases
  simp only [Value.cyclicSnapshot] at hstar
  obtain ⟨ts', rfl⟩ := hstar.inv_cyclicResLoan
  exact hr'.append (.cyclicResLoan rfl rfl (.base rfl rfl))

theorem PlaceEval.crb_step
    {Γ : LftCtx} {Ω : Env} {pre π : Path} {Q : Projs}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future initial : BC.Value} {suffix : List BC.Value}
    {T : String} {n : Nat} {cons : Bool} {as : Option (List (Option Lifetime))}
    {args : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (hp : PlaceEval Γ Ω pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future initial suffix) (.deref :: Q) .immut
      (.adt T n cons as args vs ηs) π) :
    ∃ π_l vis β_l f ts current,
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f ts current) ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) current Q .immut (.adt T n cons as args vs ηs) π := by
  cases hp with
  | ifThenElse hv => cases hv
  | cyclicResBorrow hv hQ hk hl hp =>
      cases hv; cases hQ
      exact ⟨_, _, _, _, _, _, hl, hp⟩
  | base hQ hv => cases hQ
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterSharedLoan hv | enterFakeMutLoan hv | enterVirtualMutLoan hv
  | enterVirtualBottom hv | cyclicMutLoan hv | fieldTuple hv | fieldAdt hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
  | enterGhost hv => cases hv


theorem Call.SupportedMatchPreparation.finish_reserved_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ : Env}
    {pre π_l : Path} {ℓ : LoanId} {b₀ β_l : Lifetime} {β : Option Lifetime} {vis : Bool}
    {future₀ future base f_l initial η : BC.Value} {suffix ts_l : List BC.Value} {current w : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future base suffix))
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l current))
    (hbase : BC.SharedSubtype D Δ.toBC Γ base initial)
    (hli : initial.AllValidLifetimes Γ)
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hwread : EnvRead Ω₁ (π_l ++ [PathElem.loan]) w)
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m) (hnew : SharedSubtypeVT D Δ Γ m w η)
    (hcf : BC.SourceConstructorRefines D Γ initial η) :
    ∃ Ω₂ base₂ suffix₂,
      Call.SupportedMatchPreparation D Δ Γ Ω Ω₂ ∧
      EnvRead Ω₂ pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future base₂ suffix₂) ∧
      BC.SharedSubtype D Δ.toBC Γ base₂ η := by
  have hi₁ := hprep.refinement.preserves hinv
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hi₁.core.wellFormedAndLive
  have hD := hwf₁.declsWf
  obtain ⟨base₁, suffix₁, hr₁, hbase₁⟩ := hprep.preparation.read_crb hinv hr
  obtain ⟨ts₁, w', hloan₁⟩ := hprep.preparation.read_crl hloan
  cases hwread.det (hloan₁.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  obtain ⟨π_l', vis', β_l', f_l', ts_l', current', hloan', htyped, hfuture⟩ := hwf₁.crbToCrl hr₁
  have hpath := hwf₁.toWellFormed.loanUnique hloan₁ hloan' rfl rfl
  subst π_l'
  cases hloan₁.det hloan'
  have hcurrentW := Env.wellFormed_read_at hwf₁.bindingsWf hwread
  have hbase₁c : base₁.Closed := (Env.wellFormed_read_at hwf₁.bindingsWf hr₁).2.2.2.2.2.2.1.closed
  have himage : BC.SharedSubtype D Δ.toBC Γ w.toBC initial := by
    -- TODO(exadt-w3): plain certificate: `Env.WellFormed.crbToCrl` (D-CRL) only gives
    -- `∃ τ_c, HasType w τ_c ∧ Compat τ_c base₁`; the typing at `base₁` itself is
    -- `Env.WellFormed.crlContent_hasType`, with the extended `has_type`
    -- (`∃ X ⊆ hidden(w), ⟨Γ, X, ∅⟩ ⊢^∃ toBC(w) ≤ base₁`), while
    -- `Value.source_constructor_reflection` still takes a PLAIN shared image
    -- `toBC(w) ≤ initial` (composed with `hbase₁`, `hbase`); needs the certificate
    -- migration of the reflection lemma to extended subtyping with modes.
    sorry
  obtain ⟨bases, hsnap, htable, hi₂⟩ := Call.SupportedMatchPreparation.snapshot_all hi₁
  have hreflect := Value.source_constructor_reflection hwf₁ hi₁.borrowDepAcyclic
    hwread hm hli htable himage hnew hcf
  obtain ⟨base₂, suffix₂, hr₂, -⟩ := hsnap.preparation.read_crb hi₁ hr₁
  obtain ⟨loanSame, hloanSame, hstar⟩ := hloan₁.cyclicSnapshot bases
  simp only [Value.cyclicSnapshot] at hstar
  obtain ⟨ts₂, rfl⟩ := hstar.inv_cyclicResLoan
  rw [Env.alphaAt_append hloan₁] at hreflect
  let ζ := (w.cyclicSnapshot bases true Α_c).toBC
  obtain ⟨Ω₃, hwrite⟩ :=
    hr₂.write_exists (new := .cyclicResBorrow ℓ Α_c b₀ β future₀ future ζ suffix₂)
  have hlast := hwrite.rebase_cyclicBase_from_current hi₂ hr₂ hloanSame
  exact ⟨Ω₃, ζ, suffix₂, hprep.trans (hsnap.trans hlast), hwrite.read_written, hreflect⟩

end BorrowCheck.LLBCA

end
