module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorReflection

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.cml_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {P : Projs}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {future : BC.Ty}
    {suffix : List BC.Ty} {T : String} {n : Nat} {out : Value}
    (hp : PlaceEval Γ Ω pre (.cyclicMutLoan vis ℓ Α_c α future suffix) P .immut out π)
    (hleaf : out.ConsLeaf T n) :
    ∃ π_b β promise₀ promise current₀ current child,
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child) ∧
      PlaceEval Γ Ω (π_b ++ [PathElem.cycle]) child P .immut out π := by
  cases hp with
  | ifThenElse hv => cases hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | cyclicMutLoan he hb hp => cases he; exact ⟨_, _, _, _, _, _, _, hb, hp⟩
  | base hP hout =>
      rcases hleaf with ⟨cons, αs, τs, vs, ηs, ζ, φ, rfl⟩ | ⟨τs, vs, V, rfl⟩
      · cases hout
      · cases hout
  | derefBox he hP hp | derefMutBorrow he hP hk hp | derefPinnedMutBorrow he hP hk hp
  | derefMutBorrowDerefCapa he hP hk hle hp | derefShrBorrow he hl hk hp
  | enterSharedLoan he hk hp | enterVirtualMutLoan he hk hp
  | enterFakeMutLoan he hp | enterVirtualBottom he hp
  | enterDeadMutBorrow he hp | enterDeadShrBorrow he hp
  | fieldTuple he hi hP hp | fieldAdt he hi hP hp | fieldVariants he hi hP hp => cases he

theorem Env.WellFormed.cml_payload_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {pre π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime} {γ : Option Lifetime}
    {future view promise₀ promise current₀ current target : BC.Ty} {suffix : List BC.Ty}
    {child : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allow)
    (hr : EnvRead Ω pre (.cyclicMutLoan vis ℓ Α_c α future suffix))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child))
    (hm : view ∈ future :: suffix)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan γ view) target)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ := by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _) :
    BC.SharedSubtype D Δ.toBC Γ child.toBC target := by
  have hread := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨Α, hcw⟩ := hwf.wellFormed_read_hctx hread
  have hview := hwf.cml_payload_view_le hcl hr hb hm
  have hloan : BC.SharedSubtype D Δ.toBC Γ child.toBC (.mutLoan γ view) :=
    .sharedMutLoanRightOld rfl rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ γ))
  exact BC.SubtypeM.trans hloan hs

theorem MatchPreparation.read_cmb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {β : Option Lifetime} {promise₀ promise current₀ current : BC.Ty} {child : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child)) :
    ∃ w, EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current w) := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w)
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
    {future : BC.Ty} {suffix : List BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α future suffix)) :
    ∃ f s, EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α f s) := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w)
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

end BorrowCheck.LLBCA

end
