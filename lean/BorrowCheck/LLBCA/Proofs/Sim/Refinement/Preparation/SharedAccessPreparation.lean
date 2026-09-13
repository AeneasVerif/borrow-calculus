module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SharedInitialSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedCyclicAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.PreparationFuel
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedBorrowPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem BC.Write.nil_output
    {σ new out : BC.Value} (h : BC.Write σ [] new out) : out = new :=
  h.nil_inv

private theorem BC.SharedSubtype.adt_name
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T U : String}
    {αs βs : List (Option Lifetime)} {τs σs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt U βs σs) (.adt T αs τs)) : U = T := by
  cases h with
  | refl heq => cases heq; rfl
  | adt hv ht hd hla ha hlt hs => cases hv; cases ht; rfl
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
  | mutLoanRight | shrLoanRight | cons | consAdt | adtStruct =>
      simp_all only [reduceCtorEq]

private theorem BC.Write.mutLoan_output
    {α : Option Lifetime} {σ new out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.mutLoan α σ) (.loan :: Pi) new out) :
    ∃ σ', out = .mutLoan α σ' ∧ BC.Write σ Pi new σ' :=
  h.cons_inv

private theorem BC.Write.shrLoan_output
    {α : Option Lifetime} {σ new out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.shrLoan α σ) (.loan :: Pi) new out) :
    ∃ σ', out = .shrLoan α σ' ∧ BC.Write σ Pi new σ' :=
  h.cons_inv

private theorem _root_.BorrowCheck.BC.SharedSubtype.box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.box σ) (.box τ)) :
    BC.SharedSubtype D Δ Γ σ τ := by
  cases h with
  | refl heq => cases heq; exact .refl rfl
  | box hv ht hs => cases hv; cases ht; exact hs
  | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot | mutBorrowDeadRight
  | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft | mutLoanRight
  | shrLoanRight | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.box τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.box τ) := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs => cases hv; subst ht; exact ⟨hd, hs⟩
  | refl | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | shrLoanLeft | mutLoanRight
  | shrLoanRight | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.box τ)) :
    BC.SharedSubtype D Δ Γ σ (.box τ) := by
  cases h with
  | shrLoanLeft hv ht hs => cases hv; subst ht; exact hs
  | refl | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | mutLoanRight
  | shrLoanRight | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem PlaceEval.box_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {child out : Value} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.box child) (.deref :: Q) .immut out π) :
    PlaceEval Γ Ω (pre ++ [PathElem.deref]) child Q .immut out π := by
  cases h with
  | derefBox hv hQ hp => cases hv; cases hQ; exact hp
  | base hQ hout => cases hQ
  | derefMutBorrow hv hQ hk hp | derefMutBorrowDerefCapa hv hQ hk hle hp
  | derefShrBorrow hv hl hQ hk hp | enterDeadMutBorrow hv hk hp
  | enterDeadShrBorrow hv hk hp | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp => cases hv

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise promise' σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α promise σ) (.mutBorrow (some β) promise' τ)) :
    BC.LftGe Γ α (some β) ∧ BC.Compat D promise promise' ∧
      BC.SharedSubtype D Δ Γ σ τ := by
  cases h with
  | refl heq => cases heq; exact ⟨.refl rfl, .refl rfl, .refl rfl⟩
  | mutBorrow hv ht hge hc hs => cases hv; cases ht; exact ⟨hge, hc, hs⟩
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | shrBorrow | mutLoan | shrLoan | box | tuple | bot | shrBorrowDeadRight
  | mutLoanDeadLeft | shrLoanLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs => cases hv; subst ht; exact ⟨hd, hs⟩
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | shrBorrowDeadRight | shrLoanLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  cases h with
  | shrLoanLeft hv ht hs => cases hv; subst ht; exact hs
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | shrBorrowDeadRight | mutLoanDeadLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.shrBorrow α σ) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ α (some β) ∧ BC.SharedSubtype D Δ Γ σ τ := by
  cases h with
  | refl heq => cases heq; exact ⟨.refl rfl, .refl rfl⟩
  | shrBorrow hv ht hge hs => cases hv; cases ht; exact ⟨hge, hs⟩
  | shrBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | mutBorrow | mutLoan | shrLoan | box | tuple | bot | mutBorrowDeadRight
  | mutLoanDeadLeft | shrLoanLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.shrBorrow (some β) τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.shrBorrow (some β) τ) := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs => cases hv; subst ht; exact ⟨hd, hs⟩
  | shrBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrLoanLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.shrBorrow (some β) τ)) :
    BC.SharedSubtype D Δ Γ σ (.shrBorrow (some β) τ) := by
  cases h with
  | shrLoanLeft hv ht hs => cases hv; subst ht; exact hs
  | shrBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | mutLoanDeadLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.tuple_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {vs ws : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.tuple vs) (.tuple ws)) :
    ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), BC.SharedSubtype D Δ Γ vs[i] ws[i] := by
  cases h with
  | refl heq => cases heq; exact ⟨rfl, fun i hi => .refl rfl⟩
  | tuple hv ht hlen hs => cases hv; cases ht; exact ⟨hlen, hs⟩
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | mutBorrowDeadRight
  | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_tuple_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {types : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.tuple types)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs => cases hv; subst ht; exact ⟨hd, hs⟩
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | shrLoanLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_tuple_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {types : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.tuple types)) :
    BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  cases h with
  | shrLoanLeft hv ht hs => cases hv; subst ht; exact hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n αs τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n αs τs fields) := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs => cases hv; subst ht; exact ⟨hd, hs⟩
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | shrLoanLeft | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

/-- Make the actual stored initial annotation admit the program projections.
    This is one checked initial step, not an assumed projection through the
    original annotation. The source link, frozen support, and enclosing
    binding checks are derived; the current annotation and BC image stay fixed. -/
theorem EnvRead.prepare_initial_access
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_b : Path} {ℓ : LoanId} {P_b Q : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {τ₀ σ : BC.Value} {Pi : BC.PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω π_b (.shrBorrow ℓ P_b α₀ τ₀ α σ))
    (ha : BC.Access Γ σ Q .immut (.adt T αs τs) Pi) :
    ∃ Ω₁ expanded leaf Pi₀,
      InitialPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ π_b (.shrBorrow ℓ P_b α₀ expanded α σ) ∧
      BC.SharedSubtype D Δ.toBC Γ expanded τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ expanded ∧
      BC.Access Γ expanded Q .immut leaf Pi₀ ∧
      BC.SharedSubtype D Δ.toBC Γ leaf (.adt T αs τs) ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → expanded.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' expanded) ∧
      BC.WriteRelated D Δ.toBC Γ expanded Pi₀ σ Pi ∧
      BC.ConstructorRefines D τ₀ expanded ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.BorrowDepAcyclic ∧ Ω₁.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨expanded, leaf, Pi₀, hb, he, ha₀, hs, hl, hf, hwriteRel, hctor⟩ :=
    hw.2.1.initial_access hwf.declsWf hw.2.2.1
      (hwf.allLive_of_envRead hr).2.2.2 ha
  obtain ⟨π_l, π_p, vis, β, v_l, v_p, hloan, hle, hp, hv⟩ := hwf.sbToSl hr
  obtain ⟨ρ_p, hr_p⟩ :=
    hp.envRead_output (hloan.append (Read.shrLoan rfl rfl (.base rfl rfl)))
  have hv' := SharedSubtypeVT.trans hwf.declsWf
    (Env.wellFormed_read_at hwf.bindingsWf hr_p) hv he
  have hlink : (Value.shrBorrow ℓ P_b α₀ expanded α σ).SharedBorrowLinked D Δ Γ Ω := by
    intro R id P γ₀ initial γ current hread
    obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
    cases heq
    exact ⟨π_l, π_p, vis, β, v_l, v_p, hloan, hle, hp, hv'⟩
  obtain ⟨Ω₁, hwrite⟩ := hr.write_exists
    (new := .shrBorrow ℓ P_b α₀ expanded α σ)
  have href := hwrite.initialRefine hinv hr hb hl (hf Γ) hlink
  have hprep : InitialPreparation D Δ Γ Ω Ω₁ :=
    ⟨href, hwrite.initialViews_at hr hb, hwrite.curFrame_bindings_length⟩
  have hr₁ : EnvRead Ω₁ π_b (.shrBorrow ℓ P_b α₀ expanded α σ) := by
    simpa only [List.append_nil] using hwrite.read_append.mpr (Read.base rfl rfl)
  obtain ⟨hi, hac⟩ := href.preserves hinv hacyc
  exact ⟨Ω₁, expanded, leaf, Pi₀, hprep, hr₁, hb, he, ha₀, hs, hl, hf, hwriteRel,
    hctor (hwf.allLive_of_envRead hr).2.1, hi, hac, hprep.toBC_eq⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Pull the ORIGINAL selected constructor write through a supported initial
    view. `Q` is the program projection list; `Pi` is the independently
    selected BC write path. Neither an access through the old initial nor a
    bound from the new current view to that initial is assumed.

    The output carries actual target read/support and preserves lifetime and
    deep-frozen support relative to this particular original initial view. -/
private theorem shared_access_preparation_fuel_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs_v : List (Option Lifetime)} {τs τs_v : List BC.Value} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T (some c) cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c αs τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η,
      Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.ConstructorRefines D τ₀ η := by
  by_cases hready : BC.SharedSubtype D Δ.toBC Γ τ₀ σ'
  · exact ⟨Ω, v, τ₀, .refl Ω, hr, hview, .refl rfl, hready,
      fun Γ' h => h, fun Γ' h => h, .refl D τ₀⟩
  · cases hacc with
    | base hQ hσ hPi =>
        subst Q
        subst σ
        subst Pi
        have hout := BC.Write.nil_output hwrite
        subst σ'
        cases τ₀ with
        | adt U βs υs =>
            have hU := BC.SharedSubtype.adt_name hsub
            subst U
            obtain ⟨Ω₁, w, hprep, hr₁, hview₁, hi, ha, hbc⟩ :=
              Call.prepare_shared_constructor_supported hinv hacyc hp hr hT hview
            have hD := hinv.core.wellFormedAndLive.declsWf
            obtain ⟨hbelow, htarget, hvalid⟩ :=
              hsub.constructor_common_refinement hD hT hc hw
            exact ⟨Ω₁, w, _, hprep, hr₁, hview₁, hbelow, htarget, hvalid,
              fun Γ' hf => hf.constructor hD hT hc hw,
              BC.ConstructorRefines.fold hT hc⟩
        | lit l | var name | tuple fields | box inner
        | mutBorrow α promise current | shrBorrow α inner | bot inner =>
            cases hsub with
            | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
            | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
            | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
                simp_all only [reduceCtorEq]
        | cons U n βs υs fields =>
            have hsubOriginal := hsub
            cases hsub with
            | consAdt hv ht hd hh hn hf hlen hfields =>
                cases hv
                cases ht
                have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
                  simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
                have hfold := SharedSubtypeVT.trans hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hr) hview hsubOriginal
                obtain ⟨Ω₁, w, hprep, hr₁, hcons, hi, ha, hbc⟩ :=
                  Call.prepare_shared_constructor_supported hinv hacyc hp hr hT hfold
                obtain ⟨w', hr', hold⟩ := hprep.preparation.shared_observation hinv hacyc hr hview
                have heq := hr'.det hr₁
                subst w'
                have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
                  simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
                have hindex := hold.cons_index_eq hwf₁ hr₁ hcons
                subst n
                exact (hready (hsubOriginal.constructor_target hT)).elim
            | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
            | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
            | mutLoanRight | shrLoanRight | adt | cons | adtStruct =>
                simp_all only [reduceCtorEq]
        | mutLoan α inner =>
            obtain ⟨hdead, hinner⟩ := hsub.mutLoan_adt_inv
            have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hviewInner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hdead (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hviewInner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hinner
                (.base rfl rfl rfl) hT hc hp (.base rfl rfl)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb,
              .mutLoanDeadLeft rfl rfl hdead ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan hdead hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            have hinner : BC.SharedSubtype D Δ.toBC Γ inner (.adt T αs τs) := by
              cases hsub with
              | shrLoanLeft hv ht hs => cases hv; subst ht; exact hs
              | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
              | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
              | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
                  simp_all only [reduceCtorEq]
            have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hviewInner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hviewInner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hinner
                (.base rfl rfl rfl) hT hc hp (.base rfl rfl)
            have hctor' : BC.ConstructorRefines D (.shrLoan α inner) (.shrLoan α η) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, hctor⟩
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
    | derefBox hv hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | box inner =>
            have hsinner := hsub.box_inv
            cases hview with
            | box hv ht hchild =>
                subst v
                cases ht
                have hrchild := hr.append (Read.derefBox rfl rfl (.base rfl rfl))
                have hpchild := hp.box_step
                obtain ⟨nextFuel, hnextFuel⟩ :=
                  hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                simp only [BC.Value.AllValidLifetimes] at hl₀ hl
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported hnextFuel hinv hacyc hrchild hchild
                    (BC.Value.WellFormed.box_iff.mp hw) hl₀ hl hsinner hacc hT hc hpchild hwrite₁
                obtain ⟨w', hrroot⟩ := hprep.preparation.read_box hr
                have heq := (hrroot.append (Read.derefBox rfl rfl (.base rfl rfl))).det hr₁
                subst w'
                have hctor' : BC.ConstructorRefines D (.box inner) (.box η) := by
                  rw [BC.ConstructorRefines]
                  exact hctor
                refine ⟨Ω₁, .box w, .box η, hprep, hrroot, .box rfl rfl hv₁,
                  .box rfl rfl hb, .box rfl rfl ht, hv, ?_, hctor'⟩
                intro Γ' h
                simp only [BCValueAllFrozenDeep] at h ⊢
                exact hf Γ' h
            | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
            | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
                obtain ⟨e, child, hdesc⟩ :
                    ∃ e child, v.preparationChild = some (e, child) := by
                  subst v
                  exact ⟨_, _, rfl⟩
                have hrchild := hr.append (Value.preparationChild_read hdesc)
                have hpchild := hp.preparationChild hdesc (by simp)
                have hsize := Value.preparationChild_size hdesc
                have hvchild : SharedSubtypeVT D Δ Γ child (.box inner) := by
                  subst v
                  simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.child hdesc)
                    hinv hacyc hrchild hvchild hw hl₀ hl hsub
                    (.derefBox rfl rfl rfl hacc) hT hc hpchild
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_transparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs =>
                subst v
                obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                  (hwf.sharedSubtype_refl hrchild (ToBC.total
                    (Value.WellFormed.consIndexed _ (Env.wellFormed_read_at hwf.bindingsWf hrchild))))
                  himage
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hacyc hrchild hvchild hw hl₀ hl hsub
                    (.derefBox rfl rfl rfl hacc) hT hc hpchild
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hacyc hr hborrow
                    himage hl₀ hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead Γ _ :=
                  UsableSharedLifetime.not_dead
                    ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                exact (hn hs.mutLoan_box_inv.1).elim
            | lit hv ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
            | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
            | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
                simp_all only [reduceCtorEq]
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_box_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.derefBox rfl rfl rfl hacc) hT hc hp (.derefBox rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_box_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.derefBox rfl rfl rfl hacc) hT hc hp (.derefBox rfl rfl rfl hwrite₁)
            have hctor' : BC.ConstructorRefines D (.shrLoan α inner) (.shrLoan α η) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, hctor⟩
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n βs τs fields | bot inner =>
            cases hsub with
            | refl | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
            | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
            | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
                simp_all only [reduceCtorEq]
    | derefMutBorrow hv hQ hPi hk hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | mutBorrow α promise inner =>
            obtain ⟨hge, hcompat, hsinner⟩ := hsub.mutBorrow_live_inv hl.1
            cases α with
            | none => exact (hge.not_le_none hl.1).elim
            | some a =>
                cases hview with
                | mutBorrow hv ht hle hpromise hchild =>
                    subst v
                    cases ht
                    have hrchild := hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))
                    have hpchild := hp.mutBorrow_step
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hacyc hrchild hchild
                        (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2
                        hl₀.2.2 hl.2.2 hsinner hacc hT hc hpchild hwrite₁
                    obtain ⟨w', hrroot⟩ := hprep.preparation.read_mutBorrow hr
                    have heq :=
                      (hrroot.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))).det hr₁
                    subst w'
                    have hctor' :
                        BC.ConstructorRefines D (.mutBorrow (some a) promise inner)
                          (.mutBorrow (some a) promise η) := by
                      rw [BC.ConstructorRefines]
                      exact ⟨rfl, rfl, hctor⟩
                    refine ⟨Ω₁, _, .mutBorrow (some a) promise η, hprep, hrroot,
                      .mutBorrow rfl rfl hle hpromise hv₁,
                      .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hb,
                      .mutBorrow rfl rfl hge hcompat ht,
                      fun Γ' h => ⟨h.1, h.2.1, hv Γ' h.2.2⟩, ?_, hctor'⟩
                    intro Γ' h
                    simp only [BCValueAllFrozenDeep] at h ⊢
                    exact ⟨h.1, h.2.1, hf Γ' h.2.2⟩
                | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs
                | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
                | botEnter hv hs | shrLoanLeft hv hs =>
                    obtain ⟨e, child, hdesc⟩ :
                        ∃ e child, v.preparationChild = some (e, child) := by
                      subst v
                      exact ⟨_, _, rfl⟩
                    have hrchild := hr.append (Value.preparationChild_read hdesc)
                    have hpchild := hp.preparationChild hdesc (by simp)
                    have hsize := Value.preparationChild_size hdesc
                    have hvchild :
                        SharedSubtypeVT D Δ Γ child (.mutBorrow (some a) promise inner) := by
                      subst v
                      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
                      obtain ⟨rfl, rfl⟩ := hdesc
                      exact hs
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hFuel.child hdesc)
                        hinv hacyc hrchild hvchild hw hl₀ hl
                        hsub (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefMutBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨root, hrroot, hvroot⟩ :=
                      hprep.preparation.rebuild_transparent hr hdesc hr₁ hv₁
                    exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                | cyclicMutLoan hv hm hs =>
                    subst v
                    obtain ⟨π_b, β, storedPromise, current, child, hborrow, hpchild⟩ :=
                      hp.cml_step
                    rw [Value.PreparationFuel] at hFuel
                    obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                    have hsmall := nextFuel.isLt
                    have hrchild := hborrow.append
                      (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                    have himage :=
                      hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                    have hvchild := SharedSubtypeVT.trans hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                      (hwf.sharedSubtype_refl hrchild (ToBC.total
                        (Value.WellFormed.consIndexed _
                          (Env.wellFormed_read_at hwf.bindingsWf hrchild)))) himage
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hnextFuel hborrow)
                        hinv hacyc hrchild hvchild hw hl₀ hl hsub
                        (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefMutBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                      Call.SupportedMatchPreparation.finish_cyclic_observation hinv hacyc hr hborrow
                        himage hl₀ hprep hr₁ hv₁ hctor
                    exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                | cyclicMutBorrow hv ht hge hc hs =>
                    subst v
                    exact hp.not_cyclicMutBorrow_adt.elim
                | deadMutBorrow hv ht hge hc hs =>
                    rename_i child
                    subst v
                    cases ht
                    rename_i initial storedPromise storedCurrent
                    have hwv := Env.wellFormed_read_at hwf.bindingsWf hr
                    have hd : BC.LftDead Γ initial := by
                      cases child with
                      | none => exact hwv.2.1
                      | some child => exact hwv.2.1
                    exact ((BC.LftDead.leDead hd hge).not_live hl₀.1).elim
                | mutBorrowDeadRight ht hd hc =>
                    cases ht
                    exact (hd.not_live hl₀.1).elim
                | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                    subst v
                    have hn : ¬ BC.LftDead Γ _ :=
                      UsableSharedLifetime.not_dead
                        ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                    exact (hn (hs.mutLoan_mutBorrow_live_inv hl₀.1).1).elim
                | lit hv ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
                | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan
                | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
                | shrBorrowDeadRight => simp_all only [reduceCtorEq]
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_mutBorrow_live_inv hl.1
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefMutBorrow rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_mutBorrow_live_inv hl.1
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefMutBorrow rfl rfl rfl hwrite₁)
            have hctor' : BC.ConstructorRefines D (.shrLoan α inner) (.shrLoan α η) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, hctor⟩
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | box inner | shrBorrow α inner
        | adt U βs τs | cons U n βs τs fields | bot inner =>
            cases hsub with
            | mutBorrowDeadRight ht hd hc =>
                cases ht
                exact (hd.not_live hl.1).elim
            | refl | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
            | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
            | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
                simp_all only [reduceCtorEq]
    | derefSharedBorrow hv hQ hPi hk hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | shrBorrow α inner =>
            obtain ⟨hge, hsinner⟩ := hsub.shrBorrow_live_inv hl.1
            cases α with
            | none => exact (hge.not_le_none hl.1).elim
            | some a =>
                cases hview with
                | @shrBorrow _ _ _ id projections initialLife initial currentLife storedCurrent
                    targetLife targetInner he ht hle hs =>
                    subst v
                    cases ht
                    obtain ⟨π_l, π_p, vis, β, loan, child, hloan, hloanLife, hpref,
                        hrchild, hvstored, hpchild⟩ :=
                      hp.shared_link_suffix hwf.toWellFormed hr
                    have hvchild := SharedSubtypeVT.trans hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild) hvstored hs
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hacyc hrchild hvchild
                        (BC.Value.WellFormed.shrBorrow_iff.mp hw) hl₀.2 hl.2
                        hsinner hacc hT hc hpchild hwrite₁
                    obtain ⟨initial₁, current₁, hrborrow₁, hbelowInitial, hbelowCurrent⟩ :=
                      hprep.preparation.read_sharedBorrow hinv hacyc hr
                    have hfinish :
                        ∃ Ω₂ initial₂ current₂, Call.SupportedMatchPreparation D Δ Γ Ω₁ Ω₂ ∧
                          EnvRead Ω₂ pre
                            (.shrBorrow id projections initialLife initial₂ currentLife current₂) ∧
                          BC.SharedSubtype D Δ.toBC Γ initial₂ η := by
                      by_cases hdone : BC.SharedSubtype D Δ.toBC Γ initial₁ η
                      · exact ⟨Ω₁, initial₁, current₁, .refl Ω₁, hrborrow₁, hdone⟩
                      · obtain ⟨hinv₁, hacyc₁⟩ := hprep.refinement.preserves hinv hacyc
                        have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
                          simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
                        have hwi := (Env.wellFormed_read_at hwf₁.bindingsWf hrborrow₁).2.2.1
                        have hli := (hwf₁.allLive_of_envRead hrborrow₁).2.1
                        have hleη := hv Γ hl₀.2
                        have hbi := BC.SharedSubtype.trans hwf₁.declsWf hwi hbelowInitial hs
                        have hchanged : η ≠ inner := by
                          intro heq
                          subst η
                          exact hdone hbi
                        have hhead := hctor.head_of_ne hchanged
                        have hheadI := hbi.constructor_head hli hl₀.2 hhead
                        have hheadη := hb.constructor_head hleη hl₀.2 hhead
                        obtain ⟨loan₁, hloan₁, hpref₁⟩ :=
                          hprep.preparation.shared_prefix hloan hpref hr₁
                        obtain ⟨π_f, π_i, vis_i, β_i, loan_i, child_i, hloan_i, hle_i,
                            hpref_i, hview_i⟩ := hwf₁.sbToSl hrborrow₁
                        cases hwf₁.toWellFormed.slUnique hloan₁ hloan_i
                        cases hloan₁.det hloan_i
                        have hcompare := hpref₁.prefix_compare hwf₁.toWellFormed hpref_i
                        have hcommon :
                            ∃ π_m merged,
                              PlaceEval Γ Ω₁ (π_l ++ [PathElem.loan]) loan₁ projections
                                (.deref initialLife) merged π_m ∧
                              SharedSubtypeVT D Δ Γ merged initial₁ ∧
                              SharedSubtypeVT D Δ Γ merged η := by
                          rcases hcompare with hforward | hbackward
                          · exact ⟨π_i, child_i, hpref_i, hview_i,
                              hforward.constructor_observation_forward hwf₁ rfl
                                hr₁ hv₁ hleη hheadη⟩
                          · have hri := hpref_i.read_endpoint
                              (hloan₁.append (Read.shrLoan rfl rfl (.base rfl rfl)))
                            exact ⟨π_p, w, hpref₁,
                              hbackward.constructor_observation_forward hwf₁ rfl
                                hri hview_i hli hheadI, hv₁⟩
                        obtain ⟨π_m, merged, hpref_m, hview_m, hη_m⟩ := hcommon
                        have hr_m := hpref_m.read_endpoint
                          (hloan₁.append (Read.shrLoan rfl rfl (.base rfl rfl)))
                        have hmerge :
                            ∃ ζ, BC.ConstructorRefines D initial₁ ζ ∧
                              SharedSubtypeVT D Δ Γ merged ζ ∧
                              BC.SharedSubtype D Δ.toBC Γ ζ η := by
                          exact hview_m.constructor_pullback hwf₁ hr_m hwi hli
                            hl₀.2 hbi hctor hη_m
                        obtain ⟨ζ, hζ, hvζ, hbζ⟩ := hmerge
                        obtain ⟨hlζ, hfζ⟩ := hζ.initial_support hwf₁.declsWf hwi
                        have hlink :
                            (Value.shrBorrow id projections initialLife ζ currentLife current₁).SharedBorrowLinked
                              D Δ Γ Ω₁ := by
                          intro R id' P' γ₀ initial' γ current' hread
                          obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
                          cases heq
                          exact ⟨π_l, π_m, vis, β, loan₁, merged, hloan₁,
                            hloanLife, hpref_m, hvζ⟩
                        obtain ⟨Ω₂, hw₂⟩ := hrborrow₁.write_exists
                          (new := .shrBorrow id projections initialLife ζ currentLife current₁)
                        have href₂ := hw₂.initialRefine hinv₁ hrborrow₁
                          hζ.sharedSubtype hlζ (hfζ Γ) hlink
                        have hprep₂ : Call.SupportedInitialPreparation D Δ Γ Ω₁ Ω₂ :=
                          ⟨⟨href₂, hw₂.initialViews_at hrborrow₁ hζ.sharedSubtype,
                            hw₂.curFrame_bindings_length⟩,
                            Call.initial_write_support hlζ hfζ hrborrow₁ hw₂⟩
                        exact ⟨Ω₂, ζ, current₁, .initial hprep₂, hw₂.read_written, hbζ⟩
                    obtain ⟨Ω₂, initial₂, current₂, hprep₂, hr₂, hsupport⟩ := hfinish
                    have hctor' :
                        BC.ConstructorRefines D (.shrBorrow (some a) inner)
                          (.shrBorrow (some a) η) := by
                      rw [BC.ConstructorRefines]
                      exact ⟨rfl, hctor⟩
                    refine ⟨Ω₂, _, .shrBorrow (some a) η, hprep.trans hprep₂, hr₂,
                      .shrBorrow rfl rfl hle hsupport,
                      .shrBorrow rfl rfl (.refl rfl) hb,
                      .shrBorrow rfl rfl hge ht,
                      fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
                    intro Γ' h
                    simp only [BCValueAllFrozenDeep] at h ⊢
                    exact ⟨h.1, hf Γ' h.2⟩
                | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs
                | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
                | botEnter hv hs | shrLoanLeft hv hs =>
                    obtain ⟨e, child, hdesc⟩ :
                        ∃ e child, v.preparationChild = some (e, child) := by
                      subst v
                      exact ⟨_, _, rfl⟩
                    have hrchild := hr.append (Value.preparationChild_read hdesc)
                    have hpchild := hp.preparationChild hdesc (by simp)
                    have hsize := Value.preparationChild_size hdesc
                    have hvchild : SharedSubtypeVT D Δ Γ child (.shrBorrow (some a) inner) := by
                      subst v
                      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
                      obtain ⟨rfl, rfl⟩ := hdesc
                      exact hs
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hFuel.child hdesc)
                        hinv hacyc hrchild hvchild hw hl₀ hl hsub
                        (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefShrBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨root, hrroot, hvroot⟩ :=
                      hprep.preparation.rebuild_transparent hr hdesc hr₁ hv₁
                    exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                | cyclicMutLoan he hm hs =>
                    subst v
                    obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
                    rw [Value.PreparationFuel] at hFuel
                    obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                    have hsmall := nextFuel.isLt
                    have hrchild := hborrow.append
                      (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                    have himage :=
                      hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                    have hvchild := SharedSubtypeVT.trans hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                      (hwf.sharedSubtype_refl hrchild (ToBC.total
                        (Value.WellFormed.consIndexed _
                          (Env.wellFormed_read_at hwf.bindingsWf hrchild)))) himage
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hnextFuel hborrow)
                        hinv hacyc hrchild hvchild hw hl₀ hl hsub
                        (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefShrBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                      Call.SupportedMatchPreparation.finish_cyclic_observation hinv hacyc hr hborrow
                        himage hl₀ hprep hr₁ hv₁ hctor
                    exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                | deadShrBorrow hv ht hge hs =>
                    rename_i child
                    subst v
                    cases ht
                    rename_i initial stored
                    have hwv := Env.wellFormed_read_at hwf.bindingsWf hr
                    have hd : BC.LftDead Γ initial := by
                      cases child with
                      | none => exact hwv.1
                      | some child => exact hwv.1
                    exact ((BC.LftDead.leDead hd hge).not_live hl₀.1).elim
                | shrBorrowDeadRight ht hd hc =>
                    cases ht
                    exact (hd.not_live hl₀.1).elim
                | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                    subst v
                    have hn : ¬ BC.LftDead Γ _ :=
                      UsableSharedLifetime.not_dead
                        ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                    exact (hn (hs.mutLoan_shrBorrow_live_inv hl₀.1).1).elim
                | lit hv ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
                | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | fakeMutLoan
                | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
                | mutBorrowDeadRight => simp_all only [reduceCtorEq]
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_shrBorrow_live_inv hl.1
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefShrBorrow rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_shrBorrow_live_inv hl.1
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefShrBorrow rfl rfl rfl hwrite₁)
            have hctor' : BC.ConstructorRefines D (.shrLoan α inner) (.shrLoan α η) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, hctor⟩
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | box inner | mutBorrow α promise inner
        | adt U βs τs | cons U n βs τs fields | bot inner =>
            cases hsub with
            | shrBorrowDeadRight ht hd hc =>
                cases ht
                exact (hd.not_live hl.1).elim
            | refl | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
            | mutBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
            | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
                simp_all only [reduceCtorEq]
    | enterMutableLoan hv hd hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := BC.Write.mutLoan_output hwrite
        have hD := hinv.core.wellFormedAndLive.declsWf
        have hsub₁ := BC.SharedSubtype.trans hD hw hsub
          (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
        obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
          shared_access_preparation_fuel_supported hFuel hinv hacyc hr hview hw hl₀ hl.2
            hsub₁ hacc hT hc hp hwrite₁
        exact ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb,
          .mutLoanRight rfl rfl (ht.mono (BC.Ctx.Le.kill_self _ _)), hv, hf, hctor⟩
    | enterSharedLoan hv hk hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := BC.Write.shrLoan_output hwrite
        have hD := hinv.core.wellFormedAndLive.declsWf
        have hsub₁ := BC.SharedSubtype.trans hD hw hsub
          (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
        obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
          shared_access_preparation_fuel_supported hFuel hinv hacyc hr hview hw hl₀ hl.2
            hsub₁ hacc hT hc hp hwrite₁
        exact ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, .shrLoanRight rfl rfl ht, hv, hf, hctor⟩
    | @fieldTuple _ currentChild _ currentFields i _ tail _ path _ hv hget hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨old, σ₁, hget', rfl, hwrite₁⟩ := hwrite.cons_inv
        cases Option.some.inj (hget.symm.trans hget')
        obtain ⟨hiCurrent, heqCurrent⟩ := List.getElem?_eq_some_iff.mp hget
        subst currentChild
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | tuple initialFields =>
            obtain ⟨hlen, hfields⟩ := hsub.tuple_fields
            have hiInitial : i < initialFields.length := by omega
            have hwhole := hview
            cases hview with
            | @tuple _ _ _ values types hv ht hlenV hcomponents =>
                subst v
                cases ht
                have hiValue : i < values.length := by omega
                have hrchild := hr.append
                  (Read.fieldTuple rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))
                have hpchild := hp.tuple_step (List.getElem?_eq_getElem hiValue)
                obtain ⟨nextFuel, hnextFuel⟩ :=
                  hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported hnextFuel hinv hacyc hrchild
                    (hcomponents i hiValue)
                    ((BC.Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
                    (BC.Values.AllValidLifetimes.getElem hl₀ i hiInitial)
                    (BC.Values.AllValidLifetimes.getElem hl i hiCurrent)
                    (hfields i hiInitial) hacc hT hc hpchild hwrite₁
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_tuple hinv hacyc hr hwhole hiInitial hr₁ hv₁
                have hown :
                    BC.Access Γ (.tuple initialFields) [.field i] .immut
                      initialFields[i] [.field i] :=
                  .fieldTuple rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.base rfl rfl rfl)
                have hownWrite :
                    BC.Write (.tuple initialFields) [.field i] η (.tuple (initialFields.set i η)) :=
                  .fieldTuple rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.base rfl rfl)
                obtain ⟨hlift, hfreeze⟩ := hown.write_initial_support hownWrite hv hf
                have htarget : BC.SharedSubtype D Δ.toBC Γ
                    (.tuple (initialFields.set i η)) (.tuple (currentFields.set i σ₁)) :=
                  .tuple rfl rfl (by simpa using hlen)
                    (BC.SharedSubtype.set_pair hlen hfields ht)
                have hctor' := hctor.tuple_set hiInitial
                exact ⟨Ω₁, root, _, hprep, hrroot, hvroot, hctor'.sharedSubtype,
                  htarget, hlift, hfreeze, hctor'⟩
            | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs
            | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
            | botEnter hv hs | shrLoanLeft hv hs =>
                obtain ⟨e, child, hdesc⟩ :
                    ∃ e child, v.preparationChild = some (e, child) := by
                  subst v
                  exact ⟨_, _, rfl⟩
                have hrchild := hr.append (Value.preparationChild_read hdesc)
                have hpchild := hp.preparationChild hdesc (by simp)
                have hsize := Value.preparationChild_size hdesc
                have hvchild : SharedSubtypeVT D Δ Γ child (.tuple initialFields) := by
                  subst v
                  simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.child hdesc)
                    hinv hacyc hrchild hvchild hw hl₀ hl
                    hsub (.fieldTuple rfl hget rfl rfl hacc) hT hc hpchild
                    (.fieldTuple rfl hget rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_transparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs =>
                subst v
                obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                  (hwf.sharedSubtype_refl hrchild (ToBC.total
                    (Value.WellFormed.consIndexed _ (Env.wellFormed_read_at hwf.bindingsWf hrchild))))
                  himage
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hacyc hrchild hvchild hw hl₀ hl hsub
                    (.fieldTuple rfl hget rfl rfl hacc) hT hc hpchild
                    (.fieldTuple rfl hget rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hacyc hr hborrow
                    himage hl₀ hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead Γ _ :=
                  UsableSharedLifetime.not_dead
                    ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                exact (hn hs.mutLoan_tuple_inv.1).elim
            | lit hv ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
            | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons | bot
            | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
                simp_all only [reduceCtorEq]
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_tuple_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldTuple rfl hget rfl rfl hacc) hT hc hp
                (.fieldTuple rfl hget rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_tuple_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldTuple rfl hget rfl rfl hacc) hT hc hp
                (.fieldTuple rfl hget rfl rfl hwrite₁)
            have hctor' : BC.ConstructorRefines D (.shrLoan α inner) (.shrLoan α η) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, hctor⟩
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | box inner | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n βs τs fields | bot inner =>
            cases hsub with
            | refl | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
            | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
            | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
                simp_all only [reduceCtorEq]
    | @fieldCons _ _ currentChild rootT rootN currentαs currentτs currentFields i
        _ tail _ path _ hv hget hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨old, σ₁, hget', rfl, hwrite₁⟩ := hwrite.cons_inv
        cases Option.some.inj (hget.symm.trans hget')
        obtain ⟨hiCurrent, heqCurrent⟩ := List.getElem?_eq_some_iff.mp hget
        subst currentChild
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        have run {βs : List (Option Lifetime)} {υs initialFields : List BC.Value}
            (hhead : BC.SharedSubtype D Δ.toBC Γ
              (.adt rootT βs υs) (.adt rootT currentαs currentτs))
            (hlen : initialFields.length = currentFields.length)
            (hfields : ∀ j (hj : j < initialFields.length),
              BC.SharedSubtype D Δ.toBC Γ initialFields[j] currentFields[j])
            (hctorBase : BC.ConstructorRefines D τ₀ (.cons rootT rootN βs υs initialFields))
            (hvalid : ∀ Γ', τ₀.AllValidLifetimes Γ' →
              (BC.Value.cons rootT rootN βs υs initialFields).AllValidLifetimes Γ')
            (hfrozen : ∀ Γ', BCValueAllFrozenDeep Γ' τ₀ →
              BCValueAllFrozenDeep Γ' (.cons rootT rootN βs υs initialFields))
            (hvcons : SharedSubtypeVT D Δ Γ v (.cons rootT rootN βs υs initialFields)) :
            ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
              SharedSubtypeVT D Δ Γ w η ∧ BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
              BC.SharedSubtype D Δ.toBC Γ η
                (.cons rootT rootN currentαs currentτs (currentFields.set i σ₁)) ∧
              (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
              (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
              BC.ConstructorRefines D τ₀ η := by
          have hbelow : BC.SharedSubtype D Δ.toBC Γ
              (.cons rootT rootN βs υs initialFields) τ₀ := hctorBase.sharedSubtype
          have hwe := (hbelow.wellFormed_iff hwf.declsWf).mpr hw
          have hle := hvalid Γ hl₀
          have hiInitial : i < initialFields.length := by omega
          have hwhole := hvcons
          cases hvcons with
          | @cons _ _ _ U n flag αv τv βs' υs' values types hv ht hh hlenV hcomponents =>
              subst v
              cases ht
              have hiValue : i < values.length := by omega
              have hrchild := hr.append
                (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))
              have hpchild := hp.adt_step (List.getElem?_eq_getElem hiValue)
              obtain ⟨nextFuel, hnextFuel⟩ :=
                hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hnextFuel hinv hacyc hrchild
                  (hcomponents i hiValue)
                  ((BC.Value.WellFormed.cons_iff.mp hwe).2.2 _ (List.getElem_mem hiInitial))
                  (BC.Values.AllValidLifetimes.getElem hle.2.2 i hiInitial)
                  (BC.Values.AllValidLifetimes.getElem hl.2.2 i hiCurrent)
                  (hfields i hiInitial) hacc hT hc hpchild hwrite₁
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_cons hinv hacyc hr hwhole hiInitial hr₁ hv₁
              have hown :
                  BC.Access Γ (.cons rootT rootN βs υs initialFields) [.field i] .immut
                    initialFields[i] [.field i] :=
                .fieldCons rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.base rfl rfl rfl)
              have hownWrite :
                  BC.Write (.cons rootT rootN βs υs initialFields) [.field i] η
                    (.cons rootT rootN βs υs (initialFields.set i η)) :=
                .fieldCons rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.base rfl rfl)
              obtain ⟨hlift, hfreeze⟩ := hown.write_initial_support hownWrite hv hf
              have htarget : BC.SharedSubtype D Δ.toBC Γ
                  (.cons rootT rootN βs υs (initialFields.set i η))
                  (.cons rootT rootN currentαs currentτs (currentFields.set i σ₁)) :=
                .cons rfl rfl hhead (by simpa using hlen)
                  (BC.SharedSubtype.set_pair hlen hfields ht)
              have hctor' := hctorBase.trans (hctor.cons_set hiInitial)
              exact ⟨Ω₁, root, _, hprep, hrroot, hvroot, hctor'.sharedSubtype, htarget,
                fun Γ' h => hlift Γ' (hvalid Γ' h),
                fun Γ' h => hfreeze Γ' (hfrozen Γ' h), hctor'⟩
          | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs
          | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
          | botEnter hv hs | shrLoanLeft hv hs =>
              obtain ⟨e, child, hdesc⟩ :
                  ∃ e child, v.preparationChild = some (e, child) := by
                subst v
                exact ⟨_, _, rfl⟩
              have hrchild := hr.append (Value.preparationChild_read hdesc)
              have hpchild := hp.preparationChild hdesc (by simp)
              have hsize := Value.preparationChild_size hdesc
              have hvchild : SharedSubtypeVT D Δ Γ child
                  (.cons rootT rootN βs υs initialFields) := by
                subst v
                simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
                obtain ⟨rfl, rfl⟩ := hdesc
                exact hs
              have hvold := SharedSubtypeVT.trans hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild) hvchild hbelow
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported (hFuel.child hdesc)
                  hinv hacyc hrchild hvold hw hl₀ hl
                  hsub (.fieldCons rfl hget rfl rfl hacc) hT hc hpchild
                  (.fieldCons rfl hget rfl rfl hwrite₁)
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_transparent hr hdesc hr₁ hv₁
              exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
          | cyclicMutLoan hv hm hs =>
              subst v
              obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
              rw [Value.PreparationFuel] at hFuel
              obtain ⟨nextFuel, hnextFuel⟩ := hFuel
              have hsmall := nextFuel.isLt
              have hrchild := hborrow.append
                (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
              have himageCons :=
                hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
              have himage := BC.SharedSubtype.trans hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild).toBC himageCons hbelow
              have hvchild := SharedSubtypeVT.trans hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                (hwf.sharedSubtype_refl hrchild (ToBC.total
                  (Value.WellFormed.consIndexed _ (Env.wellFormed_read_at hwf.bindingsWf hrchild))))
                himage
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported (hnextFuel hborrow)
                  hinv hacyc hrchild hvchild hw hl₀ hl hsub
                  (.fieldCons rfl hget rfl rfl hacc) hT hc hpchild
                  (.fieldCons rfl hget rfl rfl hwrite₁)
              obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                Call.SupportedMatchPreparation.finish_cyclic_observation hinv hacyc hr hborrow
                  himage hl₀ hprep hr₁ hv₁ hctor
              exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
          | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
              subst v
              have hn : ¬ BC.LftDead Γ _ :=
                UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
              exact (hn hs.mutLoan_cons_inv.1).elim
          | lit hv ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
          | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
          | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
          | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
              simp_all only [reduceCtorEq]
        cases hsub with
        | refl heq =>
            subst τ₀
            exact run (.refl rfl) rfl (fun j hj => .refl rfl) (.refl D _)
              (fun Γ' h => h) (fun Γ' h => h) hview
        | cons hv ht hh hlen hfields =>
            subst τ₀
            cases ht
            exact run hh hlen hfields (.refl D _) (fun Γ' h => h) (fun Γ' h => h) hview
        | @adtStruct _ _ _ U U_d βs βs' υs υs' fields declared
            hv ht hd hn hh hf hlen hfields =>
            subst τ₀
            subst declared
            cases ht
            have hidx : 0 < U_d.constructors.length := by omega
            have hexpand : BC.SharedSubtype D Δ.toBC Γ (.adt rootT βs υs)
                (.cons rootT 0 βs υs (U_d.fieldTypes 0 βs υs)) :=
              .adtStruct rfl rfl hd hn (.refl rfl) rfl rfl (fun j hj => .refl rfl)
            have hvcons := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hexpand
            obtain ⟨hb, ht, hlift⟩ :=
              (BC.SharedSubtype.refl rfl).constructor_common_refinement
                (Γ := Γ) (c := 0) hwf.declsWf hd hidx hw
            exact run hh hlen hfields (BC.ConstructorRefines.fold hd hidx) hlift
              (fun Γ' h => h.constructor hwf.declsWf hd hidx hw) hvcons
        | mutLoanDeadLeft hv ht hd hs =>
            subst τ₀
            subst ht
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldCons rfl hget rfl rfl hacc) hT hc hp
                (.fieldCons rfl hget rfl rfl hwrite₁)
            refine ⟨Ω₁, w, _, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self _ _)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoanLeft hv ht hs =>
            subst τ₀
            subst ht
            rename_i α inner
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hacyc hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldCons rfl hget rfl rfl hacc) hT hc hp
                (.fieldCons rfl hget rfl rfl hwrite₁)
            have hctor' : BC.ConstructorRefines D (.shrLoan α inner) (.shrLoan α η) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, hctor⟩
            refine ⟨Ω₁, w, _, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
        | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
        | adt | consAdt => simp_all only [reduceCtorEq]
termination_by (Q.length, fuel, sizeOf τ₀ + sizeOf σ + sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_all only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq]
    simp_wf
    first
    | apply Prod.Lex.left; omega
    | apply Prod.Lex.right; apply Prod.Lex.left; omega
    | apply Prod.Lex.right; apply Prod.Lex.right; omega

private theorem shared_access_preparation_fuel
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs_v : List (Option Lifetime)} {τs τs_v : List BC.Value} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T (some c) cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c αs τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η,
      MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.ConstructorRefines D τ₀ η := by
  obtain ⟨Ω₁, w, η, hprep, hr₁, hrest⟩ :=
    shared_access_preparation_fuel_supported hFuel
      hinv hacyc hr hview hw hl₀ hl hsub hacc hT hc hp hwrite
  exact ⟨Ω₁, w, η, hprep.preparation, hr₁, hrest⟩

theorem shared_access_preparation_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs_v : List (Option Lifetime)} {τs τs_v : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T (some c) cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c αs τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.ConstructorRefines D τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel_supported hFuel
    hinv hacyc hr hview hw hl₀ hl hsub hacc hT hc hp hwrite

theorem shared_access_preparation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs_v : List (Option Lifetime)} {τs τs_v : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T (some c) cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c αs τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.ConstructorRefines D τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel hFuel
    hinv hacyc hr hview hw hl₀ hl hsub hacc hT hc hp hwrite

end BorrowCheck.LLBCA

end
