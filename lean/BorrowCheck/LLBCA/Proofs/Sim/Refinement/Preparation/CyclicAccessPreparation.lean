module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorReflection

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.cml_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {P : Projs}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {future : BC.Value}
    {suffix : List BC.Value} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    (hp : PlaceEval Γ Ω pre (.cyclicMutLoan vis ℓ Α_c α future suffix) P .immut
      (.adt T n cons αs τs values ηs ζ φ) π) :
    ∃ π_b β promise₀ promise current₀ current child,
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child) ∧
      PlaceEval Γ Ω (π_b ++ [PathElem.cycle]) child P .immut
        (.adt T n cons αs τs values ηs ζ φ) π := by
  cases hp with
  | ifThenElse hv => cases hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | cyclicMutLoan he hb hp => cases he; exact ⟨_, _, _, _, _, _, _, hb, hp⟩
  | base hP hout => cases hout
  | derefBox he hP hp | derefMutBorrow he hP hk hp | derefPinnedMutBorrow he hP hk hp
  | derefMutBorrowDerefCapa he hP hk hle hp | derefShrBorrow he hl hk hp
  | enterSharedLoan he hk hp | enterVirtualMutLoan he hk hp
  | enterFakeMutLoan he hp | enterVirtualBottom he hp
  | fieldTuple he hi hP hp | fieldAdt he hi hP hp => cases he

theorem Env.WellFormed.cml_payload_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {pre π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime} {γ : Option Lifetime}
    {future view promise₀ promise current₀ current target : BC.Value} {suffix : List BC.Value}
    {child : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allow)
    (hr : EnvRead Ω pre (.cyclicMutLoan vis ℓ Α_c α future suffix))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child))
    (hm : view ∈ future :: suffix)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan γ view) target) :
    BC.SharedSubtype D Δ.toBC Γ child.toBC target := by
  have hread := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨Α, hcw⟩ := hwf.wellFormed_read hread
  have hview := hwf.cml_payload_view hr hb hm
  have hloan : BC.SharedSubtype D Δ.toBC Γ child.toBC (.mutLoan γ view) :=
    .sharedMutLoanRight rfl rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ γ))
  exact BC.SubtypeM.transRule hloan hs

theorem MatchPreparation.read_cmb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {β : Option Lifetime} {promise₀ promise current₀ current : BC.Value} {child : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child)) :
    ∃ w, EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current w) := by
  have hi {v w} (h : InitialViews D Δ Γ v w)
      (hp : ∃ c, v = .cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current c) :
      ∃ c, w = .cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨d, rfl, hc⟩ := h.invert
    exact ⟨d, rfl⟩
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ c, v = .cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current c) :
      ∃ c, w = .cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨d, rfl, hc⟩ := h.invert
    exact ⟨d, rfl⟩
  obtain ⟨w, hr', c, rfl⟩ := h.read_property hi hc hr ⟨child, rfl⟩
  exact ⟨c, hr'⟩

theorem MatchPreparation.read_cml
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α future suffix)) :
    ∃ f s, EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α f s) := by
  have hi {v w} (h : InitialViews D Δ Γ v w)
      (hp : ∃ f s, v = .cyclicMutLoan vis ℓ Α_c α f s) :
      ∃ f s, w = .cyclicMutLoan vis ℓ Α_c α f s := by
    obtain ⟨f, s, rfl⟩ := hp
    exact ⟨f, s, h.invert⟩
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ f s, v = .cyclicMutLoan vis ℓ Α_c α f s) :
      ∃ f s, w = .cyclicMutLoan vis ℓ Α_c α f s := by
    obtain ⟨f, s, rfl⟩ := hp
    obtain ⟨f', s', rfl, hf, hs⟩ := h.invert
    exact ⟨f', s', rfl⟩
  obtain ⟨w, hr', f, s, rfl⟩ := h.read_property hi hc hr ⟨future, suffix, rfl⟩
  exact ⟨f, s, hr'⟩

/-- Reflect the prepared retained observation, then propagate its new image
    through a second source-table pass. Both passes are actual checked mixed
    preparation steps; neither equates a table with its own target payload. -/
theorem MatchPreparation.finish_cyclic_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {pre π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {future promise₀ promise current₀ current τ₀ η : BC.Value} {suffix : List BC.Value} {child w : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.cyclicMutLoan vis ℓ Α_c α future suffix))
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child))
    (himage : BC.SharedSubtype D Δ.toBC Γ child.toBC τ₀)
    (hl : τ₀.AllValidLifetimes Γ)
    (hprep : MatchPreparation D Δ Γ Ω Ω₁)
    (hwread : EnvRead Ω₁ (π_b ++ [PathElem.cycle]) w)
    (hs : SharedSubtypeVT D Δ Γ w η) (hcf : BC.ConstructorRefines D τ₀ η) :
    ∃ Ω' root, MatchPreparation D Δ Γ Ω Ω' ∧ EnvRead Ω' pre root ∧
      SharedSubtypeVT D Δ Γ root η := by
  have hi₁ := hprep.refinement.preserves hinv
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hi₁.core.wellFormedAndLive
  have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨w', hwread', himage'⟩ := hprep.shared_image_bound hinv hchild himage
  cases hwread.det hwread'
  obtain ⟨c, hborrow₁⟩ := hprep.read_cmb hborrow
  cases (hborrow₁.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))).det hwread
  obtain ⟨bases₁, hsnap₁, htable₁, hi₂⟩ := MatchPreparation.snapshot_all hi₁
  have hbounds := hwf₁.toWellFormed.snapshot_bounds_read htable₁ hwread
    (hwf₁.allLive_of_envRead hwread) hwf₁.allLive
  have hD := hwf₁.declsWf
  have hww := Env.wellFormed_read_at hwf₁.bindingsWf hwread hD
  have hwv := hwf₁.allLive_read_selfref hwread
  have hwtv := toBC_allLive (hww.weak hD) hwv rfl
  have hwtc := (hww.weak hD).toBC_closed
  have hτc : τ₀.Closed := (himage'.closed_iff hD).mp hwtc
  have hlH : τ₀.AllValidLifetimes (Γ.extend Ω₁.hidden []) :=
    BC.Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) hl
  have himageH := BC.SharedSubtype.extend_nil_of_valid (X := Ω₁.hidden) hD hwtv hl
    (hww.weak hD).toBCWF.toL hwtc hτc himage'
  have hηF : η.WellFormed D Δ.toBC := hs.wellFormedWF hD hww
  have hτF : τ₀.WellFormed D Δ.toBC := himage'.wf_fwd hD (hww.weak hD).toBCWF
  have hsH := (hwf₁.sharedRead_selfref hwread).2.2 η ((hcf.initial_support hD hτF).1 Γ hl)
    (BC.Value.WellFormed.closed _ hηF) hs
  have hreflectH := Value.cyclicSnapshot_constructor_reflection hD hww
    (hwf₁.allLive_of_envRead hwread) hlH hτc hbounds himageH hsH hcf
  have hreflect := hreflectH.mono (BC.Ctx.Le.extend_nil Γ _)
  have hborrow₂ : EnvRead (Ω₁.cyclicSnapshot bases₁) π_b
      (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current (w.cyclicSnapshot bases₁ true Α_c)) :=
    hborrow₁.cyclicSnapshot_cmb bases₁
  obtain ⟨bases₂, hsnap₂, htable₂, hi₃⟩ := MatchPreparation.snapshot_all hi₂
  obtain ⟨f, s, hr₂⟩ := (hprep.trans hsnap₁).read_cml hr
  have hentry := htable₂ hborrow₂
  obtain ⟨xs, hroot, -⟩ := hr₂.cyclicSnapshot_cml bases₂
  refine ⟨_, _, hprep.trans (hsnap₁.trans hsnap₂), hroot, ?_⟩
  refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) ?_
  apply BC.SubtypeM.mutLoanDeadLeft rfl rfl (by decide) (.empty)
  rw [Env.alphaAt_append hborrow₁] at hreflect
  simpa only [hentry, Value.alphaAt] using hreflect

end BorrowCheck.LLBCA

end
