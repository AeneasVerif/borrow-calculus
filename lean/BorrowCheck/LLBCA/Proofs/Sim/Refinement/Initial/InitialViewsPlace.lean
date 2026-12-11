module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsEnv

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Initial-view changes preserve each runtime constructor and all of its
    metadata except the initial shared type. Physical children remain related. -/
theorem InitialViews.invert {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    match v with
    | .var x c => ∃ d, w = .var x d ∧ InitialViews D Δ Γ c d
    | .tuple cs => ∃ ds, w = .tuple ds ∧ InitialViewsList D Δ Γ cs ds
    | .box c => ∃ d, w = .box d ∧ InitialViews D Δ Γ c d
    | .mutBorrow ℓ α₀ α τ₀ τ c =>
        ∃ d, w = .mutBorrow ℓ α₀ α τ₀ τ d ∧ InitialViews D Δ Γ c d
    | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
        ∃ d, w = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c d ∧ InitialViews D Δ Γ c d
    | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
        ∃ d, w = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c d ∧ InitialViews D Δ Γ c d
    | .virtualMutLoan α₀ α c τ_f τs =>
        ∃ d, w = .virtualMutLoan α₀ α d τ_f τs ∧ InitialViews D Δ Γ c d
    | .fakeMutLoan α c =>
        ∃ d, w = .fakeMutLoan α d ∧ InitialViews D Δ Γ c d
    | .shrLoan vis ℓ α c =>
        ∃ d, w = .shrLoan vis ℓ α d ∧ InitialViews D Δ Γ c d
    | .shrBorrow ℓ α₀ τ₀ α τ =>
        ∃ σ₀, w = .shrBorrow ℓ α₀ σ₀ α τ ∧
          BC.SharedSubtype D Δ.toBC Γ σ₀ τ₀
    | .adt T n cons αs τs cs ηs ζ φ =>
        ∃ ds, w = .adt T n cons αs τs ds ηs ζ φ ∧ InitialViewsList D Δ Γ cs ds
    | .variants T n τs cs V =>
        ∃ ds, w = .variants T n τs ds V ∧ InitialViewsList D Δ Γ cs ds
    | .bot (some c) τ =>
        ∃ d, w = .bot (some d) τ ∧ InitialViews D Δ Γ c d
    | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c) =>
        ∃ d, w = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some d) ∧ InitialViews D Δ Γ c d
    | .deadShrBorrow α τ₀ τ (some c) =>
        ∃ d, w = .deadShrBorrow α τ₀ τ (some d) ∧ InitialViews D Δ Γ c d
    | .resLoan res ℓ a₀ α p c vis b₀ β f ts =>
        ∃ d, w = .resLoan res ℓ a₀ α p d vis b₀ β f ts ∧ InitialViews D Δ Γ c d
    | .activatedResLoan α p c β f v =>
        ∃ d, w = .activatedResLoan α p c β f d ∧ InitialViews D Δ Γ v d
    | .activatedResBorrow α p β f v =>
        ∃ d, w = .activatedResBorrow α p β f d ∧ InitialViews D Δ Γ v d
    | .cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
        ∃ d, w = .cyclicResLoan vis ℓ Α_c b₀ β f ts d ∧ InitialViews D Δ Γ c d
    | .ifThenElse s b c τ_i_0 τ =>
        ∃ d, w = .ifThenElse s b d τ_i_0 τ ∧ InitialViews D Δ Γ c d
    | _ => w = v := by
  unfold InitialViews at h
  split at h
  case h_1 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14
  | h_15 | h_16 | h_17 | h_18 | h_19 | h_20 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      exact ⟨_, rfl, hc⟩
  case h_2 | h_3 =>
      exact ⟨_, rfl, h⟩
  case h_21 =>
      cases h
      cases v with
      | resBorrow | cyclicResBorrow => rfl
      | resLoan res ℓ a₀ α p c vis b₀ β f ts | cyclicResLoan vis ℓ Α_c b₀ β f ts c
      | activatedResLoan α p τ β f c | activatedResBorrow α p β f c =>
          exact ⟨_, rfl, InitialViews.refl c⟩
      | lit q l | mutLoan vis ℓ α₀ α τ_f τs | cyclicMutLoan vis ℓ Α_c α τ_f τs
      | fnPtr f τs τ_fn => rfl
      | var x c | box c | mutBorrow ℓ α₀ α τ₀ τ c | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c
      | virtualMutLoan α₀ α c τ_f τs | fakeMutLoan α c | shrLoan vis ℓ α c =>
          exact ⟨_, rfl, InitialViews.refl _⟩
      | ifThenElse s b c τ_i_0 τ =>
          exact ⟨_, rfl, InitialViews.refl _⟩
      | tuple cs | adt T n cons αs τs cs | variants T n τs cs V =>
          exact ⟨_, rfl, InitialViewsList.refl _⟩
      | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨_, rfl, .refl⟩
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c | deadShrBorrow α τ_p τ_c c | bot c τ =>
          cases c with
          | none => rfl
          | some c => exact ⟨_, rfl, InitialViews.refl _⟩

theorem InitialViews.invert_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    match w with
    | .var x d => ∃ c, v = .var x c ∧ InitialViews D Δ Γ c d
    | .tuple ds => ∃ cs, v = .tuple cs ∧ InitialViewsList D Δ Γ cs ds
    | .box d => ∃ c, v = .box c ∧ InitialViews D Δ Γ c d
    | .mutBorrow ℓ a₀ α p₀ p d => ∃ c, v = .mutBorrow ℓ a₀ α p₀ p c ∧ InitialViews D Δ Γ c d
    | .cyclicMutBorrow ℓ Α_c β p₀ p t₀ t d =>
        ∃ c, v = .cyclicMutBorrow ℓ Α_c β p₀ p t₀ t c ∧ InitialViews D Δ Γ c d
    | .pinnedMutBorrow ℓ a₀ β_c p₀ p t d =>
        ∃ c, v = .pinnedMutBorrow ℓ a₀ β_c p₀ p t c ∧ InitialViews D Δ Γ c d
    | .virtualMutLoan a₀ α d f ts =>
        ∃ c, v = .virtualMutLoan a₀ α c f ts ∧ InitialViews D Δ Γ c d
    | .fakeMutLoan α d => ∃ c, v = .fakeMutLoan α c ∧ InitialViews D Δ Γ c d
    | .shrLoan vis ℓ α d => ∃ c, v = .shrLoan vis ℓ α c ∧ InitialViews D Δ Γ c d
    | .shrBorrow ℓ a₀ p α t =>
        ∃ p₀, v = .shrBorrow ℓ a₀ p₀ α t ∧ BC.SharedSubtype D Δ.toBC Γ p p₀
    | .adt T n cons αs ts ds ηs ζ φ =>
        ∃ cs, v = .adt T n cons αs ts cs ηs ζ φ ∧ InitialViewsList D Δ Γ cs ds
    | .variants T n ts ds V =>
        ∃ cs, v = .variants T n ts cs V ∧ InitialViewsList D Δ Γ cs ds
    | .bot (some d) t => ∃ c, v = .bot (some c) t ∧ InitialViews D Δ Γ c d
    | .deadMutBorrow α p₀ p t₀ t (some d) =>
        ∃ c, v = .deadMutBorrow α p₀ p t₀ t (some c) ∧ InitialViews D Δ Γ c d
    | .deadShrBorrow α t₀ t (some d) =>
        ∃ c, v = .deadShrBorrow α t₀ t (some c) ∧ InitialViews D Δ Γ c d
    | .resLoan res ℓ a₀ α p d vis b₀ β f ts =>
        ∃ c, v = .resLoan res ℓ a₀ α p c vis b₀ β f ts ∧ InitialViews D Δ Γ c d
    | .activatedResLoan α p t β f d =>
        ∃ c, v = .activatedResLoan α p t β f c ∧ InitialViews D Δ Γ c d
    | .activatedResBorrow α p β f d =>
        ∃ c, v = .activatedResBorrow α p β f c ∧ InitialViews D Δ Γ c d
    | .cyclicResLoan vis ℓ Α_c b₀ β f ts d =>
        ∃ c, v = .cyclicResLoan vis ℓ Α_c b₀ β f ts c ∧ InitialViews D Δ Γ c d
    | .ifThenElse s b d τ_i_0 τ =>
        ∃ c, v = .ifThenElse s b c τ_i_0 τ ∧ InitialViews D Δ Γ c d
    | _ => v = w := by
  unfold InitialViews at h
  split at h
  case h_1 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14
  | h_15 | h_16 | h_17 | h_18 | h_19 | h_20 =>
      obtain ⟨he, hc⟩ := h
      cases he
      exact ⟨_, rfl, hc⟩
  case h_2 | h_3 => exact ⟨_, rfl, h⟩
  case h_21 =>
      cases h
      cases v with
      | lit | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | fnPtr => rfl
      | var x c | box c | mutBorrow ℓ a₀ α p₀ p c | cyclicMutBorrow ℓ Α_c α p₀ p t₀ t c
      | pinnedMutBorrow ℓ a₀ β_c p₀ p t c
      | virtualMutLoan a₀ α c f ts | fakeMutLoan α c | shrLoan vis ℓ α c
      | resLoan res ℓ a₀ α p c vis b₀ β f ts | cyclicResLoan vis ℓ Α_c b₀ β f ts c
      | activatedResLoan α p t β f c | activatedResBorrow α p β f c =>
          exact ⟨_, rfl, InitialViews.refl c⟩
      | ifThenElse s b c τ_i_0 τ =>
          exact ⟨_, rfl, InitialViews.refl c⟩
      | tuple cs | adt T n cons αs ts cs | variants T n ts cs V =>
          exact ⟨_, rfl, InitialViewsList.refl cs⟩
      | shrBorrow ℓ a₀ p α t => exact ⟨_, rfl, .refl⟩
      | deadMutBorrow α p₀ p t₀ t c | deadShrBorrow α t₀ t c | bot c t =>
          cases c with
          | none => rfl
          | some c => exact ⟨_, rfl, InitialViews.refl c⟩

theorem InitialViewsList.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} {i : Nat} {v : Value}
    (h : InitialViewsList D Δ Γ vs ws) (hv : vs[i]? = some v) :
    ∃ w, ws[i]? = some w ∧ InitialViews D Δ Γ v w := by
  have hp := h.getElem? i
  rw [hv] at hp
  cases hw : ws[i]? with
  | none =>
      rw [hw] at hp
      cases hp
  | some w =>
      rw [hw] at hp
      cases hp with
      | some hr => exact ⟨w, rfl, hr⟩

/-- Transport a finite place derivation through initial-view changes, including
    shared and cyclic jumps, without any acyclicity or uniqueness assumption. -/
theorem Env.InitialViews.placeEval
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω Ω' : Env}
    {π π' : Path} {v w out : Value} {P : Projs} {k : Capa}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω')
    (hrel : LLBCA.InitialViews D Δ Γ v w)
    (h : PlaceEval Γp Ω π v P k out π') :
    ∃ out', PlaceEval Γp Ω' π w P k out' π' ∧
      LLBCA.InitialViews D Δ Γ out out' := by
  induction h generalizing w with
  | enterReservedLoan hv hk hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterReservedLoan rfl hk he, ho⟩
  | enterActivatedResLoan hv hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterActivatedResLoan rfl he, ho⟩
  | enterActivatedResBorrow hv hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterActivatedResBorrow rfl he, ho⟩
  | cyclicResBorrow hv hp hk hl hi ih =>
      subst_vars
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      obtain ⟨c, rfl, hc⟩ := hloan.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .cyclicResBorrow rfl rfl hk hl' he, ho⟩
  | base hp hv =>
      subst_vars
      exact ⟨w, .base rfl rfl, hrel⟩
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .ifThenElse rfl he, ho⟩
  | derefBox hv hp hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefBox rfl rfl he, ho⟩
  | derefMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefMutBorrow rfl rfl hk he, ho⟩
  | derefPinnedMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefPinnedMutBorrow rfl rfl hk he, ho⟩
  | derefMutBorrowDerefCapa hv hp hk hle hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefMutBorrowDerefCapa rfl rfl rfl hle he, ho⟩
  | derefShrBorrow hv hl hk hr ih =>
      subst_vars
      obtain ⟨σ₀, rfl, hs⟩ := hrel.invert
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      obtain ⟨c, rfl, hc⟩ := hloan.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefShrBorrow rfl hl' hk he, ho⟩
  | enterSharedLoan hv hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterSharedLoan rfl hk he, ho⟩
  | enterVirtualMutLoan hv hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterVirtualMutLoan rfl hk he, ho⟩
  | enterFakeMutLoan hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterFakeMutLoan rfl he, ho⟩
  | cyclicMutLoan hv hb hr ih =>
      subst_vars
      obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      obtain ⟨c, rfl, hc⟩ := hborrow.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .cyclicMutLoan rfl hb' he, ho⟩
  | enterVirtualBottom hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterVirtualBottom rfl he, ho⟩
  | enterDeadMutBorrow hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterDeadMutBorrow rfl he, ho⟩
  | enterDeadShrBorrow hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterDeadShrBorrow rfl he, ho⟩
  | fieldTuple hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert
      obtain ⟨c, hget', hc⟩ := hcs.lookup hget
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .fieldTuple rfl hget' rfl he, ho⟩
  | fieldAdt hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert
      obtain ⟨c, hget', hc⟩ := hcs.lookup hget
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .fieldAdt rfl hget' rfl he, ho⟩
  | fieldVariants hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert
      obtain ⟨c, hget', hc⟩ := hcs.lookup hget
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .fieldVariants rfl hget' rfl he, ho⟩

theorem InitialViewsList.lookup_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} {i : Nat} {w : Value}
    (h : InitialViewsList D Δ Γ vs ws) (hw : ws[i]? = some w) :
    ∃ v, vs[i]? = some v ∧ InitialViews D Δ Γ v w := by
  have hp := h.getElem? i
  rw [hw] at hp
  cases hv : vs[i]? with
  | none =>
      rw [hv] at hp
      cases hp
  | some v =>
      rw [hv] at hp
      cases hp with
      | some hr => exact ⟨v, rfl, hr⟩

/-- Transport a place derivation of the refined environment back to the
    original one, with the same runtime path. -/
theorem Env.InitialViews.placeEval_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω Ω' : Env}
    {π π' : Path} {v w out : Value} {P : Projs} {k : Capa}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω')
    (hrel : LLBCA.InitialViews D Δ Γ v w)
    (h : PlaceEval Γp Ω' π w P k out π') :
    ∃ out₀, PlaceEval Γp Ω π v P k out₀ π' := by
  induction h generalizing v with
  | enterReservedLoan hv hk hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterReservedLoan rfl hk he⟩
  | enterActivatedResLoan hv hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterActivatedResLoan rfl he⟩
  | enterActivatedResBorrow hv hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterActivatedResBorrow rfl he⟩
  | cyclicResBorrow hv hp hk hl hi ih =>
      subst_vars
      have hb : v = _ := hrel.invert_back
      subst hb
      obtain ⟨loan, hl', hloan⟩ := hΩ.read_back hl
      obtain ⟨c, rfl, hc⟩ := hloan.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .cyclicResBorrow rfl rfl hk hl' he⟩
  | base hp hv =>
      subst_vars
      exact ⟨v, .base rfl rfl⟩
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .ifThenElse rfl he⟩
  | derefBox hv hp hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefBox rfl rfl he⟩
  | derefMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefMutBorrow rfl rfl hk he⟩
  | derefPinnedMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefPinnedMutBorrow rfl rfl hk he⟩
  | derefMutBorrowDerefCapa hv hp hk hle hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefMutBorrowDerefCapa rfl rfl rfl hle he⟩
  | derefShrBorrow hv hl hk hr ih =>
      subst_vars
      obtain ⟨σ₀, rfl, hs⟩ := hrel.invert_back
      obtain ⟨loan, hl', hloan⟩ := hΩ.read_back hl
      obtain ⟨c, rfl, hc⟩ := hloan.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefShrBorrow rfl hl' hk he⟩
  | enterSharedLoan hv hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterSharedLoan rfl hk he⟩
  | enterVirtualMutLoan hv hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterVirtualMutLoan rfl hk he⟩
  | enterFakeMutLoan hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterFakeMutLoan rfl he⟩
  | cyclicMutLoan hv hb hr ih =>
      subst_vars
      have hl : v = _ := hrel.invert_back
      subst hl
      obtain ⟨borrow, hb', hborrow⟩ := hΩ.read_back hb
      obtain ⟨c, rfl, hc⟩ := hborrow.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .cyclicMutLoan rfl hb' he⟩
  | enterVirtualBottom hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterVirtualBottom rfl he⟩
  | enterDeadMutBorrow hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterDeadMutBorrow rfl he⟩
  | enterDeadShrBorrow hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterDeadShrBorrow rfl he⟩
  | fieldTuple hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert_back
      obtain ⟨c, hget', hc⟩ := hcs.lookup_back hget
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .fieldTuple rfl hget' rfl he⟩
  | fieldAdt hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert_back
      obtain ⟨c, hget', hc⟩ := hcs.lookup_back hget
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .fieldAdt rfl hget' rfl he⟩
  | fieldVariants hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert_back
      obtain ⟨c, hget', hc⟩ := hcs.lookup_back hget
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .fieldVariants rfl hget' rfl he⟩

end BorrowCheck.LLBCA

end
