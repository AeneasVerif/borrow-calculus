module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicBaseRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedCyclicAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorReflection

@[expose] public section

namespace BorrowCheck.LLBCA

theorem MatchPreparation.read_crl
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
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
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ ts c, v = .cyclicResLoan vis ℓ Α_c b₀ β future ts c) :
      ∃ ts c, w = .cyclicResLoan vis ℓ Α_c b₀ β future ts c := by
    obtain ⟨ts, c, rfl⟩ := hp
    obtain ⟨d, ts', rfl, -, hd⟩ := h.invert
    exact ⟨ts', d, rfl⟩
  obtain ⟨w, hr', ts, c, rfl⟩ := h.read_property hi hc hr ⟨suffix, current, rfl⟩
  exact ⟨ts, c, hr'⟩

theorem MatchPreparation.read_crb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future initial : BC.Value} {suffix : List BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future initial suffix)) :
    ∃ initial' suffix', EnvRead Ω' pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future initial' suffix') ∧
      BC.Subtype D Δ.toBC (Γ.extend Ω.hidden []) ∅ initial' initial := by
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
      rw [h₀.refinement.hidden_eq] at hp₁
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
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {Q : Projs}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future initial : BC.Value} {suffix : List BC.Value}
    {T : String} {n : Nat} {cons : Bool} {as : Option (List (Option Lifetime))}
    {args : List BC.Value} {vs : List Value}
    (hp : PlaceEval Γ Ω pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future initial suffix) (.deref :: Q) .immut
      (.adt T n cons as args vs ηs ζ φ) π) :
    ∃ π_l vis β_l f ts current,
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f ts current) ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) current Q .immut (.adt T n cons as args vs ηs ζ φ) π := by
  cases hp with
  | ifThenElse hv => cases hv
  | cyclicResBorrow hv hQ hk hl hp =>
      cases hv; cases hQ
      exact ⟨_, _, _, _, _, _, hl, hp⟩
  | base hQ hv => cases hQ
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | derefPinnedMutBorrow hv
  | enterSharedLoan hv | enterFakeMutLoan hv | enterVirtualMutLoan hv
  | enterVirtualBottom hv | cyclicMutLoan hv | fieldTuple hv | fieldAdt hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv => cases hv


theorem Call.SupportedMatchPreparation.finish_reserved_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {pre π_l : Path} {ℓ : LoanId} {b₀ β_l : Lifetime} {β : Option Lifetime} {vis : Bool}
    {future₀ future base f_l initial η : BC.Value} {suffix ts_l : List BC.Value} {current w : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future base suffix))
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l current))
    (hbase : BC.SharedSubtype D Δ.toBC (Γ.extend Ω.hidden []) base initial)
    (hli : initial.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hwread : EnvRead Ω₁ (π_l ++ [PathElem.loan]) w)
    (hnew : SharedSubtypeVT D Δ (Γ.extend Ω.hidden []) w η)
    (hcf : BC.SourceConstructorRefines D (Γ.extend Ω.hidden []) initial η) :
    ∃ Ω₂ base₂ suffix₂,
      Call.SupportedMatchPreparation D Δ Γ Ω Ω₂ ∧
      EnvRead Ω₂ pre (.cyclicResBorrow ℓ Α_c b₀ β future₀ future base₂ suffix₂) ∧
      BC.SharedSubtype D Δ.toBC (Γ.extend Ω.hidden []) base₂ η := by
  have hi₁ := hprep.refinement.preserves hinv
  have hhid : Ω₁.hidden = Ω.hidden := hprep.refinement.hidden_eq
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hi₁.core.wellFormedAndLive
  have hwfH : Env.WellFormedAndLive D Δ (Γ.extend Ω.hidden []) Ω₁ := by
    have h := hwf₁.extend_hidden
      (by simpa only [Env.consAnonList_nil] using hi₁.hiddenWf.not_live)
    rwa [hhid] at h
  obtain ⟨base₁, suffix₁, hr₁, hbase₁⟩ := hprep.preparation.read_crb hinv hr
  obtain ⟨ts₁, w', hloan₁⟩ := hprep.preparation.read_crl hloan
  cases hwread.det (hloan₁.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  obtain ⟨π_l', vis', β_l', f_l', ts_l', current', hloan', htyped, hfuture⟩ :=
    hwf₁.toWellFormed.crbToCrlH hr₁
  rw [hhid] at htyped
  have hpath := hwf₁.toWellFormed.loanUnique hloan₁ hloan' rfl rfl
  subst π_l'
  cases hloan₁.det hloan'
  have himage : BC.SharedSubtype D Δ.toBC (Γ.extend Ω.hidden []) w.toBC initial :=
    .transRule (htyped.toSharedRec)
      (.transRule (hbase₁.toSharedRec) hbase)
  obtain ⟨bases, hsnap, htable, hi₂⟩ := Call.SupportedMatchPreparation.snapshot_all hi₁
  rw [hhid] at htable
  have hreflect := Value.source_constructor_reflection hwfH
    (by rw [hhid, BC.LftCtx.extend_hidden_idem]) hi₁.borrowDepAcyclic hwread hli htable
    himage hnew hcf
  obtain ⟨base₂, suffix₂, hr₂, -⟩ := hsnap.preparation.read_crb hi₁ hr₁
  obtain ⟨loanSame, hloanSame, hstar⟩ := hloan₁.cyclicSnapshot bases
  simp only [Value.cyclicSnapshot] at hstar
  obtain ⟨ts₂, rfl⟩ := hstar.inv_cyclicResLoan
  rw [← hhid, Env.alphaAt_append hloan₁] at hreflect
  let ζ := (w.cyclicSnapshot bases true Α_c).toBC
  obtain ⟨Ω₃, hwrite⟩ :=
    hr₂.write_exists (new := .cyclicResBorrow ℓ Α_c b₀ β future₀ future ζ suffix₂)
  have hlast := hwrite.rebase_cyclicBase_from_current hi₂ hr₂ hloanSame
  rw [hhid] at hreflect
  exact ⟨Ω₃, ζ, suffix₂, hprep.trans (hsnap.trans hlast), hwrite.read_written, hreflect⟩

end BorrowCheck.LLBCA

end
