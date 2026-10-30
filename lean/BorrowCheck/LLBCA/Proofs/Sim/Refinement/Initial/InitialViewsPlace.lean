module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsEnv
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.LLBCA.Proofs.Typing.PositionalWrite

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Initial-view changes preserve each runtime constructor and all of its
    metadata except the initial shared type. Physical children remain related. -/
theorem InitialViews.invert {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    match v with
    | .var x c => ∃ d, w = .var x d ∧ InitialViews D Δ Γ c d
    | .tuple cs => ∃ ds, w = .tuple ds ∧ InitialViewsList D Δ Γ cs ds
    | .box c => ∃ d, w = .box d ∧ InitialViews D Δ Γ c d
    | .mutBorrow ℓ α₀ α τ₀ τ c =>
        ∃ d, w = .mutBorrow ℓ α₀ α τ₀ τ d ∧ InitialViews D Δ Γ c d
    | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
        ∃ d, w = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c d ∧ InitialViews D Δ Γ c d
    | .virtualMutLoan α₀ α c τ_f τs =>
        ∃ d, w = .virtualMutLoan α₀ α d τ_f τs ∧ InitialViews D Δ Γ c d
    | .fakeMutLoan α c =>
        ∃ d, w = .fakeMutLoan α d ∧ InitialViews D Δ Γ c d
    | .shrLoan vis ℓ α c =>
        ∃ d, w = .shrLoan vis ℓ α d ∧ InitialViews D Δ Γ c d
    | .shrBorrow ℓ α₀ τ₀ α τ =>
        ∃ σ₀, w = .shrBorrow ℓ α₀ σ₀ α τ ∧
          BC.SharedSubtype D Δ.toBC Γ σ₀ τ₀
    | .adt T n cons αs τs cs ηs =>
        ∃ ds, w = .adt T n cons αs τs ds ηs ∧ InitialViewsList D Δ Γ cs ds
    | .bot (some c) τ =>
        ∃ d, w = .bot (some d) τ ∧ InitialViews D Δ Γ c d
    | .resLoan res ℓ a₀ α p c vis b₀ β f ts =>
        ∃ d, w = .resLoan res ℓ a₀ α p d vis b₀ β f ts ∧ InitialViews D Δ Γ c d
    | .activatedResLoan α p c β f v ηs =>
        ∃ d, w = .activatedResLoan α p c β f d ηs ∧ InitialViews D Δ Γ v d
    | .activatedResBorrow α p β f v =>
        ∃ d, w = .activatedResBorrow α p β f d ∧ InitialViews D Δ Γ v d
    | .cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
        ∃ d, w = .cyclicResLoan vis ℓ Α_c b₀ β f ts d ∧ InitialViews D Δ Γ c d
    | .ifThenElse s b c τ_i_0 τ =>
        ∃ d, w = .ifThenElse s b d τ_i_0 τ ∧ InitialViews D Δ Γ c d
    | .ghost c ηs => ∃ d, w = .ghost d ηs ∧ InitialViews D Δ Γ c d
    | _ => w = v := by
  unfold InitialViews at h
  split at h
  case h_1 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13
  | h_14 | h_15 | h_16 =>
      obtain ⟨heq, hc⟩ := h
      cases heq
      exact ⟨_, rfl, hc⟩
  case h_2 | h_3 =>
      exact ⟨_, rfl, h⟩
  case h_18 =>
      cases h
      cases v with
      | resBorrow | cyclicResBorrow => rfl
      | resLoan res ℓ a₀ α p c vis b₀ β f ts | cyclicResLoan vis ℓ Α_c b₀ β f ts c
      | activatedResLoan α p τ β f c | activatedResBorrow α p β f c =>
          exact ⟨_, rfl, InitialViews.refl c⟩
      | lit q l | mutLoan vis ℓ α₀ α τ_f τs | cyclicMutLoan vis ℓ Α_c α τ_f τs
      | fnPtr f τs τ_fn => rfl
      | var x c | box c | mutBorrow ℓ α₀ α τ₀ τ c | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c
      | virtualMutLoan α₀ α c τ_f τs | fakeMutLoan α c | shrLoan vis ℓ α c =>
          exact ⟨_, rfl, InitialViews.refl _⟩
      | ifThenElse s b c τ_i_0 τ =>
          exact ⟨_, rfl, InitialViews.refl _⟩
      | ghost c ηs => exact ⟨_, rfl, InitialViews.refl _⟩
      | tuple cs | adt T n cons αs τs cs _ =>
          exact ⟨_, rfl, InitialViewsList.refl _⟩
      | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨_, rfl, .refl rfl⟩
      | deadMutBorrow | deadShrBorrow => rfl
      | bot c τ =>
          cases c with
          | none => rfl
          | some c => exact ⟨_, rfl, InitialViews.refl _⟩

theorem InitialViews.invert_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    match w with
    | .var x d => ∃ c, v = .var x c ∧ InitialViews D Δ Γ c d
    | .tuple ds => ∃ cs, v = .tuple cs ∧ InitialViewsList D Δ Γ cs ds
    | .box d => ∃ c, v = .box c ∧ InitialViews D Δ Γ c d
    | .mutBorrow ℓ a₀ α p₀ p d => ∃ c, v = .mutBorrow ℓ a₀ α p₀ p c ∧ InitialViews D Δ Γ c d
    | .cyclicMutBorrow ℓ Α_c β p₀ p t₀ t d =>
        ∃ c, v = .cyclicMutBorrow ℓ Α_c β p₀ p t₀ t c ∧ InitialViews D Δ Γ c d
    | .virtualMutLoan a₀ α d f ts =>
        ∃ c, v = .virtualMutLoan a₀ α c f ts ∧ InitialViews D Δ Γ c d
    | .fakeMutLoan α d => ∃ c, v = .fakeMutLoan α c ∧ InitialViews D Δ Γ c d
    | .shrLoan vis ℓ α d => ∃ c, v = .shrLoan vis ℓ α c ∧ InitialViews D Δ Γ c d
    | .shrBorrow ℓ a₀ p α t =>
        ∃ p₀, v = .shrBorrow ℓ a₀ p₀ α t ∧ BC.SharedSubtype D Δ.toBC Γ p p₀
    | .adt T n cons αs ts ds ηs =>
        ∃ cs, v = .adt T n cons αs ts cs ηs ∧ InitialViewsList D Δ Γ cs ds
    | .bot (some d) t => ∃ c, v = .bot (some c) t ∧ InitialViews D Δ Γ c d
    | .resLoan res ℓ a₀ α p d vis b₀ β f ts =>
        ∃ c, v = .resLoan res ℓ a₀ α p c vis b₀ β f ts ∧ InitialViews D Δ Γ c d
    | .activatedResLoan α p t β f d ηs =>
        ∃ c, v = .activatedResLoan α p t β f c ηs ∧ InitialViews D Δ Γ c d
    | .activatedResBorrow α p β f d =>
        ∃ c, v = .activatedResBorrow α p β f c ∧ InitialViews D Δ Γ c d
    | .cyclicResLoan vis ℓ Α_c b₀ β f ts d =>
        ∃ c, v = .cyclicResLoan vis ℓ Α_c b₀ β f ts c ∧ InitialViews D Δ Γ c d
    | .ifThenElse s b d τ_i_0 τ =>
        ∃ c, v = .ifThenElse s b c τ_i_0 τ ∧ InitialViews D Δ Γ c d
    | .ghost d ηs => ∃ c, v = .ghost c ηs ∧ InitialViews D Δ Γ c d
    | _ => v = w := by
  unfold InitialViews at h
  split at h
  case h_1 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13
  | h_14 | h_15 | h_16 =>
      obtain ⟨he, hc⟩ := h
      cases he
      exact ⟨_, rfl, hc⟩
  case h_2 | h_3 => exact ⟨_, rfl, h⟩
  case h_18 =>
      cases h
      cases v with
      | lit | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | fnPtr => rfl
      | var x c | box c | mutBorrow ℓ a₀ α p₀ p c | cyclicMutBorrow ℓ Α_c α p₀ p t₀ t c
      | virtualMutLoan a₀ α c f ts | fakeMutLoan α c | shrLoan vis ℓ α c
      | resLoan res ℓ a₀ α p c vis b₀ β f ts | cyclicResLoan vis ℓ Α_c b₀ β f ts c
      | activatedResLoan α p t β f c | activatedResBorrow α p β f c =>
          exact ⟨_, rfl, InitialViews.refl c⟩
      | ifThenElse s b c τ_i_0 τ =>
          exact ⟨_, rfl, InitialViews.refl c⟩
      | ghost c ηs => exact ⟨_, rfl, InitialViews.refl c⟩
      | tuple cs | adt T n cons αs ts cs _ => exact ⟨_, rfl, InitialViewsList.refl cs⟩
      | shrBorrow ℓ a₀ p α t => exact ⟨_, rfl, .refl rfl⟩
      | deadMutBorrow | deadShrBorrow => rfl
      | bot c t =>
          cases c with
          | none => rfl
          | some c => exact ⟨_, rfl, InitialViews.refl c⟩

theorem InitialViewsList.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π π' : Path} {v w out : Value} {P : Projs} {k : Capa}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω')
    (hrel : LLBCA.InitialViews D Δ Γ v w)
    (h : PlaceEval Γ Ω π v P k out π') :
    ∃ out', PlaceEval Γ Ω' π w P k out' π' ∧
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
  | enterGhost hv hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterGhost rfl he, ho⟩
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

theorem InitialViewsList.lookup_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π π' : Path} {v w out : Value} {P : Projs} {k : Capa}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω')
    (hrel : LLBCA.InitialViews D Δ Γ v w)
    (h : PlaceEval Γ Ω' π w P k out π') :
    ∃ out₀, PlaceEval Γ Ω π v P k out₀ π' := by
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
  | enterGhost hv hi ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterGhost rfl he⟩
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

/-- Initial-only preparation does not change the hidden lifetimes. -/
theorem InitialViews.hiddenAdt_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) : w.hiddenAdt = v.hiddenAdt := by
  cases v with
  | resBorrow | cyclicResBorrow | lit | fnPtr | deadMutBorrow | mutLoan | cyclicMutLoan
  | deadShrBorrow =>
      rw [h.invert]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨σ₀, rfl, _⟩ := h.invert
      simp only [Value.hiddenAdt]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | activatedResLoan α p τ β f c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | ghost c ηs =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | activatedResBorrow α p β f c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | var x c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.hiddenAdt]
      exact hr.hiddenAdt_eq
  | bot c τ =>
      cases c with
      | none => rw [h.invert]
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          simp only [Value.hiddenAdt]
          exact hr.hiddenAdt_eq
  | tuple vs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      have hmap : ds.map Value.hiddenAdt = vs.map Value.hiddenAdt := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        have hsize := List.sizeOf_lt_of_mem
          (List.getElem_mem (show i < vs.length by simpa using h2))
        simp only [List.getElem_map]
        exact (hr.forall₂.get (by simpa using h2) (by simpa using h1)).hiddenAdt_eq
      simp only [Value.hiddenAdt]
      rw [show ∀ l : List Value, l.foldl (fun acc v => acc ∪ v.hiddenAdt) ∅ =
          (l.map Value.hiddenAdt).foldl (fun acc s => acc ∪ s) ∅ from
          fun l => by rw [List.foldl_map], hmap, List.foldl_map]
  | adt T n cons αs τs vs ηs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      have hmap : ds.map Value.hiddenAdt = vs.map Value.hiddenAdt := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        have hsize := List.sizeOf_lt_of_mem
          (List.getElem_mem (show i < vs.length by simpa using h2))
        simp only [List.getElem_map]
        exact (hr.forall₂.get (by simpa using h2) (by simpa using h1)).hiddenAdt_eq
      simp only [Value.hiddenAdt]
      rw [show ∀ l : List Value, l.foldl (fun acc v => acc ∪ v.hiddenAdt) ∅ =
          (l.map Value.hiddenAdt).foldl (fun acc s => acc ∪ s) ∅ from
          fun l => by rw [List.foldl_map], hmap, List.foldl_map]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Initial-view refinement keeps the retained lists. -/
theorem InitialViews.retained_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) : w.retained = v.retained := by
  cases v with
  | resBorrow | cyclicResBorrow | lit | fnPtr | deadMutBorrow | mutLoan | cyclicMutLoan
  | deadShrBorrow =>
      rw [h.invert]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨σ₀, rfl, _⟩ := h.invert
      simp only [Value.retained]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | activatedResLoan α p τ β f c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | ghost c ηs =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | activatedResBorrow α p β f c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | var x c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | shrLoan vis ℓ α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.retained]
      rw [hr.retained_eq]
  | bot c τ =>
      cases c with
      | none => rw [h.invert]
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          simp only [Value.retained]
          rw [hr.retained_eq]
  | tuple vs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      have hmap : ds.map Value.retained = vs.map Value.retained := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        have hsize := List.sizeOf_lt_of_mem
          (List.getElem_mem (show i < vs.length by simpa using h2))
        simp only [List.getElem_map]
        exact (hr.forall₂.get (by simpa using h2) (by simpa using h1)).retained_eq
      simp only [Value.retained]
      rw [show ∀ l : List Value, l.foldl (fun acc v => acc + v.retained) 0 =
          (l.map Value.retained).foldl (fun acc s => acc + s) 0 from
          fun l => by rw [List.foldl_map], hmap, List.foldl_map]
  | adt T n cons αs τs vs ηs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      have hmap : ds.map Value.retained = vs.map Value.retained := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        have hsize := List.sizeOf_lt_of_mem
          (List.getElem_mem (show i < vs.length by simpa using h2))
        simp only [List.getElem_map]
        exact (hr.forall₂.get (by simpa using h2) (by simpa using h1)).retained_eq
      simp only [Value.retained]
      rw [show ∀ l : List Value, l.foldl (fun acc v => acc + v.retained) 0 =
          (l.map Value.retained).foldl (fun acc s => acc + s) 0 from
          fun l => by rw [List.foldl_map], hmap, List.foldl_map]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Initial-view refinement keeps the hidden lifetimes (ADT hidden lists and retained lists). -/
theorem InitialViews.hiddenOf_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) : w.hiddenOf = v.hiddenOf := by
  simp only [Value.hiddenOf, h.hiddenAdt_eq, h.retained_eq]

theorem InitialViews.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} {τ : BC.Value}
    (h : InitialViews D Δ Γ v w) (ht : v.toBC = τ) : w.toBC = τ :=
  h.toBC_eq.trans ht

theorem InitialViews.compatType_exact {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} {τ : BC.Value}
    (h : InitialViews D Δ Γ v w) (ht : CompatType D v τ) : CompatType D w τ := by
  simpa only [CompatType, h.toBC_eq] using ht

/-- Structural forgettability is unchanged by initial-only preparation,
    including retained values and named-variable forget constraints. -/
theorem InitialViews.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s : LftCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {inside : Bool}
    {v w : Value}
    (h : InitialViews D Δ Γ_s v w) (hf : ForgettableU D Δ Γ μ Α Y U inside v) :
    ForgettableU D Δ Γ μ Α Y U inside w := by
  cases hf with
  | resLoan hv hY hcs ht hnf hc hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .resLoan rfl hY hcs (by rw [hr.toBC_eq]; exact ht) (by rw [hr.toBC_eq]; exact hnf)
        (hr.forgettable hc) hf
  | resBorrow hv hfT hfF =>
      subst v
      rw [h.invert]
      exact .resBorrow rfl hfT hfF
  | cyclicResLoan hv hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .cyclicResLoan rfl hf
  | cyclicResBorrow hv hf =>
      subst v
      rw [h.invert]
      exact .cyclicResBorrow rfl hf
  | activatedResLoan hv hnf hloan hc =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .activatedResLoan rfl hnf hloan (hr.forgettable hc)
  | ghost hv hc =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .ghost rfl (hr.forgettable hc)
  | activatedResBorrow hv hf hc =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .activatedResBorrow rfl hf (hr.forgettable hc)
  | var hv hx =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .var rfl hx
  | lit hv =>
      subst v
      rw [h.invert]
      exact .lit rfl
  | fnPtr hv =>
      subst v
      rw [h.invert]
      exact .fnPtr rfl
  | @tuple _ _ Α _ _ inside v vs Ys Us hv hlenY hsumY hfund hlenU hsumU hUs hf =>
      subst v
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      refine .tuple rfl (by omega) hsumY ?_ (by omega) hsumU hUs ?_
      · intro i hi hi'
        have hh := (hr.forall₂.get (by omega) hi).hiddenOf_eq
        simp only [List.get_eq_getElem] at hh
        rw [hh]
        exact hfund i (by omega) hi'
      intro i hi hi' hi''
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem (show i < vs.length by omega))
      exact (hr.forall₂.get (by omega) hi).forgettable (hf i (by omega) hi' hi'')
  | mutBorrow hv hY hcs hs hnf hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .mutBorrow rfl hY hcs (by rw [hr.toBC_eq]; exact hs) (by rw [hr.toBC_eq]; exact hnf)
        (hr.forgettable hf)
  | deadMutBorrow hv hnf =>
      subst v
      rw [h.invert]
      exact .deadMutBorrow rfl hnf
  | mutLoan hv hf =>
      subst v
      rw [h.invert]
      exact .mutLoan rfl hf
  | cyclicMutLoan hv hf =>
      subst v
      rw [h.invert]
      exact .cyclicMutLoan rfl hf
  | cyclicMutBorrow hv hY hcs hs hin =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .cyclicMutBorrow rfl hY hcs hs (by rw [hr.hiddenOf_eq]; exact hr.forgettable hin)
  | virtualMutLoan hv hloan hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .virtualMutLoan rfl hloan (hr.forgettable hf)
  | fakeMutLoan hv hi hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .fakeMutLoan rfl hi (hr.forgettable hf)
  | shrLoan hv hi hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .shrLoan rfl hi (hr.forgettable hf)
  | shrBorrow hv =>
      subst v
      obtain ⟨σ₀, rfl, hs⟩ := h.invert
      exact .shrBorrow rfl
  | @deadShrBorrow _ _ Α _ _ inside v β τ c hv =>
      subst v
      rw [h.invert]
      exact .deadShrBorrow rfl
  | box hv hf =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .box rfl (hr.forgettable hf)
  | @adt _ _ Α _ _ inside v T T_d n cons αs τs vs ηs γs Γ' Ys Us hv hT hα hτ hc hlen hfold hnil
      hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs hf =>
      subst v
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hT hα hτ hc (hlen'.symm.trans hlen) hfold hnil hγ hγcs hΓ' (Ys := Ys)
        (Us := Us)
        (by omega) (by omega) ?_ ?_ hUs ?_
      · intro hcn
        refine ⟨(hconsY hcn).1, (hconsY hcn).2.1, fun i hi hi' => ?_⟩
        have hh := (hr.forall₂.get (by omega) hi).hiddenOf_eq
        simp only [List.get_eq_getElem] at hh
        rw [hh]
        exact (hconsY hcn).2.2 i (by omega) hi'
      · intro hcn i hi hi'
        rw [hnconsY hcn i (by omega) hi']
        have hh := (hr.forall₂.get (by omega) hi).hiddenOf_eq
        simp only [List.get_eq_getElem] at hh
        rw [hh]
      intro i hi hi' hi''
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem (show i < vs.length by omega))
      exact (hr.forall₂.get (by omega) hi).forgettable (hf i (by omega) hi' hi'')
  | @bot _ _ Α _ _ inside v c τ hv =>
      subst v
      cases c with
      | none =>
          rw [h.invert]
          exact .bot rfl
      | some c =>
          obtain ⟨d, rfl, hr⟩ := h.invert
          exact .bot rfl
  | ifThenElse hv hc ht =>
      subst v
      obtain ⟨d, rfl, hr⟩ := h.invert
      exact .ifThenElse rfl (hr.forgettable hc) ht
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Initial-view refinement keeps the list held by the root. -/
theorem InitialViews.own_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) : w.own = v.own := by
  unfold InitialViews at h
  split at h
  case h_2 | h_3 => rfl
  case h_18 =>
      cases h
      rfl
  case h_10 =>
      obtain ⟨hh, -⟩ := h
      cases hh
      exact Value.own_adt_congr
  case h_5 =>
      obtain ⟨hh, hrec⟩ := h
      cases hh
      simp only [Value.own, hrec.hiddenOf_eq]
  case h_1 | h_4 | h_6 | h_7 | h_8 | h_9 | h_11 | h_12 | h_13 | h_14 | h_15
  | h_16 | h_17 =>
      obtain ⟨hh, -⟩ := h
      cases hh
      rfl

/-- Related lists have the same length and pointwise related elements. -/
private theorem InitialViewsList.get_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws) :
    ws.length = vs.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < ws.length), InitialViews D Δ Γ vs[i] ws[i] := by
  have hf := InitialViewsList.forall₂ h
  exact ⟨hf.length_eq.symm, fun i hi hi' => List.forall₂_iff_get.mp hf |>.2 i hi hi'⟩

/-- Initial-view changes keep the list held by a dead mutable borrow or an activated reserved
    loan. -/
private theorem InitialViews.bindable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) {ηs : List Lifetime} (hb : v.Bindable ηs) :
    w.Bindable ηs := by
  cases hb with
  | deadMutBorrow hv =>
    subst hv
    have hw : w = Value.deadMutBorrow _ _ _ _ _ ηs := h.invert
    exact .deadMutBorrow hw
  | activatedResLoan hv =>
    subst hv
    obtain ⟨d, rfl, _⟩ := h.invert
    exact .activatedResLoan rfl

/-- **Initial-view changes keep a positional typing**: they keep the structure, the BC image,
    the hidden lifetimes and the list `own(·)` of every node; HasType-Bot by
    `InitialViews.forgettable`. -/
theorem HasTypeY.of_initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (ht : HasTypeY D Δ Γ Α Y U v τ) :
    ∀ w : Value, InitialViews D Δ Γ_s v w → HasTypeY D Δ Γ Α Y U w τ := by
  induction ht with
  | exact htgt hY hnf =>
    intro w h
    refine .exact (htgt.trans h.toBC_eq.symm) ?_ (h.toBC_eq ▸ hnf)
    rw [h.hiddenOf_eq, h.own_eq]
    exact hY
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    intro w h
    refine .tail (ih w h) hch hY hU hU₁ (fun hne => ?_) hcons hnf
    obtain ⟨ηs, hb, hle⟩ := hbind hne
    exact ⟨ηs, h.bindable hb, hle⟩
  | tuple hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro w h
    subst hsrc
    obtain ⟨ws, rfl, hws⟩ := h.invert
    obtain ⟨hlen', hget⟩ := InitialViewsList.get_rel hws
    exact .tuple rfl htgt (by omega) (by omega) hsum
      (fun i hi hi' => by
        rw [(hget i (by omega) hi).hiddenOf_eq]
        exact hfund i (by omega) hi')
      (by omega) hsumU hUs
      (fun i hi hi' hi'' hi''' => ih i (by omega) hi' hi'' hi''' _ (hget i (by omega) hi))
  | cons hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro w h
    subst hsrc
    obtain ⟨ws, rfl, hws⟩ := h.invert
    obtain ⟨hlen', hget⟩ := InitialViewsList.get_rel hws
    exact .cons rfl htgt (by omega) (by omega) hsum
      (fun k hk hk' => by
        rw [(hget k (by omega) hk).hiddenOf_eq]
        exact hfund k (by omega) hk')
      (by omega) hsumU hUs
      (fun k hk hk' hk'' hk''' => ih k (by omega) hk' hk'' hk''' _ (hget k (by omega) hk))
  | fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlen hlenY hsum hfund
      hlenU hsumU hUs hdisjU _ ih =>
    intro w h
    subst hsrc
    obtain ⟨ws, rfl, hws⟩ := h.invert
    obtain ⟨hlen', hget⟩ := InitialViewsList.get_rel hws
    exact .fold rfl htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ (by omega)
      (by omega) hsum
      (fun k hk hk' => by
        rw [(hget k (by omega) hk).hiddenOf_eq]
        exact hfund k (by omega) hk')
      (by omega) hsumU hUs hdisjU
      (fun k hk hk' hk'' hk''' => ih k (by omega) hk' hk'' hk''' _ (hget k (by omega) hk))
  | cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    refine .cyclicMutBorrow rfl htgt hge hnf hp hnfp hnfp' (by rw [hd.hiddenOf_eq]; exact hY₂)
      hY₂U hcs hY₂d hch hnfc_c hnfc ?_
    rw [hd.hiddenOf_eq]
    exact ih d hd
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj (ih d hd)
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact .resLoan rfl htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj (ih d hd)
  | shrLoanHidden hsrc _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact .shrLoanHidden rfl (ih d hd)
  | ghost hsrc _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact .ghost rfl (ih d hd)
  | box hsrc htgt _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact .box rfl htgt (ih d hd)
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    intro w h
    refine .bot htgt hY (by rw [h.hiddenOf_eq]; exact hYh) hc (h.toBC_eq ▸ hch) hxf hcompat ?_
      (h.compatType_exact hct) (h.toBC_eq ▸ hnf)
    show ForgettableU D Δ _ none _ w.hiddenOf w.hiddenOf false w
    rw [h.hiddenOf_eq]
    exact h.forgettable hf
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact .ifThenElseTrue rfl htgt hYv hUv hUvY hdisj hnf (ih d hd)
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro w h
    subst hsrc
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact .ifThenElseFalse rfl htgt hYv hUv hUvY hdisj hnf (ih d hd)

/-- Initial-view changes preserve ordinary typing even in killed contexts:
    the exact converted type is unchanged. -/
theorem InitialViews.hasType_exact {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Value}
    (h : InitialViews D Δ Γ v w) (ht : HasType D Δ Γ' Α v τ) : HasType D Δ Γ' Α w τ := by
  unfold HasType at ht ⊢
  rw [h.hiddenOf_eq]
  exact HasTypeY.of_initialViews ht w h

end BorrowCheck.LLBCA

end
