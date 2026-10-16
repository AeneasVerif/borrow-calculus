module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.PendingCurrentPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicReservedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SharedCorePrefix
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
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
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

namespace BorrowCheck.LLBCA


/-- Place evaluation stops at a function pointer: it has no projection. -/
private theorem PlaceEval.fnPtr_inv {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {P : Projs}
    {k : Capa} {w : Value}
    (h : PlaceEval Γ Ω π (.fnPtr f τs τ_fn τ_fn_0) P k w π') :
    P = [] ∧ w = .fnPtr f τs τ_fn τ_fn_0 := by
  cases h with
  | base hP hv => exact ⟨hP, hv⟩
  | ifThenElse hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
  | derefShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
  | cyclicMutLoan hv | enterVirtualBottom hv | enterActivatedResBorrow hv
  | cyclicResBorrow hv | enterReservedLoan hv | enterActivatedResLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

private theorem BC.Write.nil_output
    {σ new out : BC.Value} (h : BC.Write σ [] new out) : out = new :=
  h.nil_inv

private theorem BC.SharedSubtype.adt_name
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T U : String}
    {αs βs : List (Option BC.LftVar)} {τs σs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt U βs σs) (.adt T αs τs)) : U = T := by
  have he := h.toShape
  simp only [BC.Value.shape] at he
  exact (BC.Shape.adt.inj he).1

private theorem BC.Write.mutLoan_output
    {α : Option BC.LftVar} {σ new out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.mutLoan α σ) (.loan :: Pi) new out) :
    ∃ σ', out = .mutLoan α σ' ∧ BC.Write σ Pi new σ' :=
  h.cons_inv

private theorem BC.Write.shrLoan_output
    {α : Option BC.LftVar} {σ new out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.shrLoan α σ) (.loan :: Pi) new out) :
    ∃ σ', out = .shrLoan α σ' ∧ BC.Write σ Pi new σ' :=
  h.cons_inv

private theorem _root_.BorrowCheck.BC.SharedSubtype.box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.box σ) (.box τ)) :
    BC.SharedSubtype D Δ Γ σ τ := by
  obtain ⟨inner, he, hs⟩ := h.box_source (by intros; simp) (by intros; simp) (by intros; simp)
  cases he
  exact hs

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.box τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.box τ) := by
  exact ⟨h.mutLoan_dead_of_fields (kind := 0) rfl,
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.box τ)) :
    BC.SharedSubtype D Δ Γ σ (.box τ) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem PlaceEval.box_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {child out : Value} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.box child) (.deref :: Q) .immut out π) :
    PlaceEval Γ Ω (pre ++ [PathElem.deref]) child Q .immut out π := by
  cases h with
  | derefBox hv hQ hp => cases hv; cases hQ; exact hp
  | base hQ hout => cases hQ
  | derefMutBorrow hv hQ hk hp | derefMutBorrowDerefCapa hv hQ hk hle hp
  | derefShrBorrow hv hl hk hp
  | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterActivatedResBorrow hv hp | cyclicResBorrow hv hl hQ hk hp
  | enterReservedLoan hv hk hp | enterActivatedResLoan hv hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | ifThenElse hv hp => cases hv

/- Targets of a shared subtyping from a conditional type: conditionals, bottoms,
   ended borrows, and loan wrappers around such targets. -/
private def conditionalReach (Γ : BC.LftCtx) : BC.Value → Prop
  | .ifThenElse .. | .bot _ => True
  | .mutBorrow α _ _ | .shrBorrow α _ => BC.LftDead Γ α
  | .resBorrow _ _ β _ => BC.LftDead Γ β
  | .mutLoan α inner => BC.LftDead Γ α → conditionalReach Γ inner
  | .shrLoan _ inner => conditionalReach Γ inner
  | .resLoan α _ _ β future => BC.LftDead Γ α ∧ (BC.LftDead Γ β → conditionalReach Γ future)
  | _ => False

private theorem conditionalReach_forward
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) : conditionalReach Γ v → conditionalReach Γ w := by
  induction h using BC.SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun hc => ih₁ (ih₀ hc)
  | literalValue hs ht => subst hs; exact fun hc => hc.elim
  | mutBorrow hs ht hge hp hi ih =>
      subst hs; subst ht
      exact fun hd => hd.leDead hge
  | shrBorrow hs ht hge hi ih =>
      subst hs; subst ht
      exact fun hd => hd.leDead hge
  | mutLoan hs ht hle hi ih =>
      subst hs; subst ht
      exact fun hc hd => ih (hc (hd.leDead hle))
  | shrLoan hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | resBorrow hs ht hα hβ hp hf ih =>
      subst hs; subst ht
      exact fun hd => hd.leDead hβ
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      exact id
  | resBorrowRight hs ht =>
      subst hs; subst ht
      exact id
  | resLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      exact fun hr => ⟨hr.1.leDead hα, fun hd => ihf (hr.2 (hd.leDead hβ))⟩
  | resLoanActivate hs ht hd hpc hcf =>
      subst hs; subst ht
      exact fun hr => hr.2
  | resLoanDeadRight hs ht hd hpc hcf =>
      subst hs; subst ht
      exact fun hr => ⟨hd, hr⟩
  | box hs ht | tuple hs ht | adt hs ht | cons hs ht | consAdt hs ht | adtStruct hs ht
  | symbolicElim hs ht | symbolicSubtype hs ht | fnPtr hs ht =>
      subst hs
      exact fun hc => hc.elim
  | bot hs ht =>
      subst ht
      exact fun _ => trivial
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      exact fun hc => ih (hc hd)
  | shrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro hc hd
      rw [BC.LftCtx.kill_eq_of_dead hd] at ih
      exact ih hc
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | ifThenElse hs ht =>
      subst ht
      exact fun _ => trivial
  | covariant | contravariant | invariant => trivial

private theorem conditionalReach_access
    {Γ : BC.LftCtx} {σ leaf : BC.Value} {Q : Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (ha : BC.Access Γ σ Q k leaf Pi) :
    σ.AllValidLifetimes Γ → conditionalReach Γ σ → conditionalReach Γ leaf := by
  induction ha with
  | base hps he hps' =>
      subst he
      exact fun _ hc => hc
  | derefBox hv | fieldTuple hv | fieldCons hv =>
      subst hv
      exact fun _ hc => hc.elim
  | derefMutBorrow hv | derefSharedBorrow hv =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | enterMutableLoan hv hd hps hps' hi ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | enterSharedLoan hv hk hps hps' hi ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | @enterReservedLoan _ _ _ _ _ α _ _ _ _ _ _ hv hlive =>
      subst hv
      intro hl hc
      cases α with
      | none => exact hlive.elim
      | some α => exact (hlive.not_dead hc.1).elim

/-- A BC access through a shared view of a conditional type never reaches an ADT. -/
private theorem conditional_access_not_adt
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {s : SymbolId}
    {left right σ : BC.Value} {Q : Projs} {k : BC.Capa} {Pi : BC.PathElems}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (hsub : BC.SharedSubtype D Δ Γ (.ifThenElse s left right) σ)
    (hl : σ.AllValidLifetimes Γ) (ha : BC.Access Γ σ Q k (.adt T αs τs) Pi) : False :=
  conditionalReach_access ha hl (conditionalReach_forward hsub trivial)

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {β : Lifetime} {promise promise' σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α promise σ) (.mutBorrow (some β) promise' τ)) :
    BC.LftGe Γ α (some β) ∧ BC.SharedSubtype D Δ Γ promise' promise ∧
      BC.SharedSubtype D Δ Γ σ τ := by
  obtain ⟨a, p, inner, he, hg, hc, hs⟩ :=
    h.mutBorrow_source (fun hd => hd.not_live hl) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp)
  cases he
  exact ⟨hg, hc, hs⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {β : Lifetime} {promise σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  classical
  have hd : ¬ BC.LftDead Γ (some β) := fun hd => hd.not_live hl
  exact ⟨h.mutLoan_dead_of_fields (kind := 2) (β := some β) (fields := [τ])
    (by simp only [BC.accessFields, ↓reduceIte, if_neg hd]),
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {β : Lifetime} {promise σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {β : Lifetime} {σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.shrBorrow α σ) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ α (some β) ∧ BC.SharedSubtype D Δ Γ σ τ := by
  obtain ⟨a, inner, he, hg, hs⟩ := h.shrBorrow_source (fun hd => hd.not_live hl)
    (by intros; simp) (by intros; simp) (by intros; simp)
  cases he
  exact ⟨hg, hs⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {β : Lifetime} {σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.shrBorrow (some β) τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.shrBorrow (some β) τ) := by
  classical
  have hd : ¬ BC.LftDead Γ (some β) := fun hd => hd.not_live hl
  exact ⟨h.mutLoan_dead_of_fields (kind := 3) (β := some β) (fields := [τ])
    (by simp only [BC.accessFields, ↓reduceIte, if_neg hd]),
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {β : Lifetime} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.shrBorrow (some β) τ)) :
    BC.SharedSubtype D Δ Γ σ (.shrBorrow (some β) τ) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.tuple_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {vs ws : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.tuple vs) (.tuple ws)) :
    ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), BC.SharedSubtype D Δ Γ vs[i] ws[i] := by
  obtain ⟨fields, he, hn, hs⟩ := h.tuple_source (by intros; simp) (by intros; simp) (by intros; simp)
  cases he
  exact ⟨hn, hs⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_tuple_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ : BC.Value} {types : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.tuple types)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  exact ⟨h.mutLoan_dead_of_fields (kind := 1) rfl,
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_tuple_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ : BC.Value} {types : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.tuple types)) :
    BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) := by
  exact ⟨h.mutLoan_cons_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩


/-- Make the actual stored initial annotation admit the program projections.
    This is one checked initial step, not an assumed projection through the
    original annotation. The source link, frozen support, and enclosing
    binding checks are derived; the current annotation and BC image stay fixed. -/
theorem EnvRead.prepare_initial_access
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_b : Path} {ℓ : LoanId} {Q : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {τ₀ σ : BC.Value} {Pi : BC.PathElems}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α σ))
    (ha : BC.Access Γ σ Q .immut (.adt T αs τs) Pi) :
    ∃ Ω₁ expanded leaf Pi₀,
      InitialPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ π_b (.shrBorrow ℓ α₀ expanded α σ) ∧
      BC.SharedSubtype D Δ.toBC Γ expanded τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ expanded ∧
      BC.Access Γ expanded Q .immut leaf Pi₀ ∧
      BC.SharedSubtype D Δ.toBC Γ leaf (.adt T αs τs) ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → expanded.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' expanded) ∧
      BC.WriteRelated D Δ.toBC Γ expanded Pi₀ σ Pi ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨π_l, vis, β, v_l, hloan, hle, hv⟩ := hwf.sbToSl hr
  have hr_p := hloan.append (Read.shrLoan rfl rfl (.base rfl rfl))
  have hco : BC.AccessCoherent D Δ.toBC Γ τ₀ :=
    hwf.accessCoherent hinv.borrowDepAcyclic hr_p hv
  have hall := hwf.allLive_of_envRead hr
  obtain ⟨expanded, leaf, Pi₀, hb, he, ha₀, hs, hl, hf, hwriteRel⟩ :=
    hw.2.1.initial_access hwf.declsWf hw.2.2.1.toL hall.2.1 hco hall.2.2.2 ha
  have hv' := SharedSubtypeVT.trans hwf.declsWf
    (Env.wellFormed_read_at hwf.bindingsWf hr_p) hv he
  have hlink : (Value.shrBorrow ℓ α₀ expanded α σ).SharedBorrowLinked D Δ Γ Ω := by
    intro R id γ₀ initial γ current hread
    obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
    cases heq
    exact ⟨π_l, vis, β, v_l, hloan, hle, hv'⟩
  obtain ⟨Ω₁, hwrite⟩ := hr.write_exists
    (new := .shrBorrow ℓ α₀ expanded α σ)
  have href := hwrite.initialRefine hinv hr hb hl (hf Γ) hlink
  have hprep : InitialPreparation D Δ Γ Ω Ω₁ :=
    ⟨href, hwrite.initialViews_at hr hb, hwrite.curFrame_bindings_length⟩
  have hr₁ : EnvRead Ω₁ π_b (.shrBorrow ℓ α₀ expanded α σ) := by
    simpa only [List.append_nil] using hwrite.read_append.mpr (Read.base rfl rfl)
  have hi := href.preserves hinv
  exact ⟨Ω₁, expanded, leaf, Pi₀, hprep, hr₁, hb, he, ha₀, hs, hl, hf, hwriteRel,
    hi, hprep.toBC_eq⟩

private def reservedInitialRank : BC.Value → Nat
  | .resLoan .. | .resBorrow .. => 1
  | _ => 0

private theorem natPairLex_of_le {a b c d : Nat} (h : a ≤ b) (h' : c < d) :
    Prod.Lex (· < ·) (· < ·) (a, c) (b, d) := by
  rcases lt_or_eq_of_le h with hs | he
  · exact .left _ _ hs
  · subst a
    exact .right _ h'

private theorem Call.SupportedMatchPreparation.initial_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {pre : Path} {v w : Value} {initial base refined target : BC.Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ Γ v initial)
    (hw : initial.WellFormedV D Δ.toBC) (hl : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hlbc : base.LCv [])
    (hb : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base refined)
    (hr₁ : EnvRead Ω₁ pre w) (hnew : SharedSubtypeVT D Δ Γ w refined)
    (ht : BC.SharedSubtype D Δ.toBC Γ refined target) :
    ∃ η, SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η initial ∧ BC.SharedSubtype D Δ.toBC Γ η target ∧
      (∀ Γ', initial.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' initial → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ initial η :=
  hprep.source_initial_pullback hinv hr hold hw hl hlb hlbc hb hctor hr₁ hnew ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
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
    {αs : List (Option BC.LftVar)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ) (hσc : σ.LCv [])
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η,
      Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hnoConditional : ∀ s left right, τ₀ ≠ .ifThenElse s left right := by
    intro s left right he
    subst τ₀
    exact conditional_access_not_adt hsub hl hacc
  by_cases hready : BC.SharedSubtype D Δ.toBC Γ τ₀ σ'
  · exact ⟨Ω, v, τ₀, .refl Ω, hr, hview, .refl rfl, hready,
      fun Γ' h => h, fun Γ' h => h, .refl τ₀⟩
  · cases hacc with
    | enterReservedLoan hv hlive hk hQ hPi hacc =>
        subst σ; subst Q; subst Pi
        rename_i pσ cσ fσ aσ bσ Q Pi
        cases aσ with
        | none => cases hlive
        | some aσ =>
            have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hwholeAccess : BC.Access Γ (.resLoan (some aσ) pσ cσ bσ fσ) Q .immut
                (.adt T αs τs) (.loan :: Pi) :=
              .enterReservedLoan rfl hlive hk rfl rfl hacc
            have hco : BC.AccessCoherent D Δ.toBC Γ τ₀ :=
              hwf.accessCoherent hinv.borrowDepAcyclic hr hview
            obtain ⟨aσ', haσ, hliveσ⟩ := BC.LftLiveNonempty.iff_exists.mp hlive
            cases haσ
            rcases hsub.live_reserved_source hliveσ with hrl | hml | hsl
            · obtain ⟨a, p, initial, b, f, rfl⟩ := hrl
              cases b with
              | none =>
                -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
                sorry
              | some b =>
                -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
                sorry
            · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
            · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
    | base hQ hσ hPi =>
        subst Q
        subst σ
        subst Pi
        have hout := BC.Write.nil_output hwrite
        subst σ'
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | adt U βs υs =>
            have hU := BC.SharedSubtype.adt_name hsub
            subst U
            obtain ⟨Ω₁, w, hprep, hr₁, hview₁, hi, hbc⟩ :=
              Call.prepare_shared_constructor_supported hinv hp hr hT hview
            have hD := hinv.core.wellFormedAndLive.declsWf
            obtain ⟨hbelow, htarget, hvalid⟩ :=
              hsub.constructor_common_refinement_of_subtype hD hT hc hw.2
            exact ⟨Ω₁, w, _, hprep, hr₁, hview₁, hbelow, htarget, hvalid,
              fun Γ' hf => hf.constructor hD hT hc hw.2,
              .legacy (BC.ConstructorRefines.fold hT hc)⟩
        | lit l | var name | tuple fields | box inner
        | mutBorrow α promise current | shrBorrow α inner | bot inner | resBorrow | fnPtr =>
            have hh := sharedAdtHead_back hsub rfl
            cases hh
        | resLoan α promise current β future =>
            have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hfold := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hsub
            obtain ⟨Ω₁, w, hprep, hr₁, hcons, hi, hbc⟩ :=
              Call.prepare_shared_constructor_supported hinv hp hr hT hfold
            obtain ⟨w', hr', hold⟩ := hprep.preparation.shared_observation hinv hr hview
            cases hr'.det hr₁
            have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
              simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
            obtain ⟨η, hctor, hv, ht⟩ := hold.constructor_pullback
              hwf₁ hr₁ hw hl₀ hl hσc hsub (BC.ConstructorRefines.fold hT hc) hcons
            obtain ⟨hvalid, hfrozen⟩ := hctor.initial_supportRec hwf.declsWf hw.2
            exact ⟨Ω₁, w, η, hprep, hr₁, hv, hctor.sharedSubtypeRec hwf.declsWf hw.2,
              ht, hvalid, hfrozen, .legacy hctor⟩
        | cons U n υs fields =>
            have he := hsub.toShape
            simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
            cases he.1
            have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hfold := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hsub
            obtain ⟨Ω₁, w, hprep, hr₁, hcons, hi, hbc⟩ :=
              Call.prepare_shared_constructor_supported hinv hp hr hT hfold
            obtain ⟨w', hr', hold⟩ := hprep.preparation.shared_observation hinv hr hview
            have heq := hr'.det hr₁
            subst w'
            have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
              simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
            have hindex := hold.cons_index_eq hwf₁ hr₁ hcons
            subst n
            exact (hready (hsub.constructor_target hwf.declsWf hT hw.2)).elim
        | mutLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | shrLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
    | derefBox hv hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | box inner =>
            have hsinner := hsub.box_inv
            cases hview with
            | box hv ht hchild =>
              -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
            | virtualMutLoanSkip hv hs
            | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
            | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
                obtain ⟨e, child, hdesc⟩ :
                    ∃ e child, v.sharedPreparationChild = some (e, child) := by
                  subst v
                  exact ⟨_, _, rfl⟩
                have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
                have hpchild := hp.sharedPreparationChild hdesc (by simp)
                have hsize := Value.sharedPreparationChild_size hdesc
                have hvchild : SharedSubtypeVT D Δ Γ child (.box inner) := by
                  subst v
                  simp only [Value.sharedPreparationChild, Value.preparationChild,
                    Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                    hinv hrchild hvchild hw hl₀ hl hσc hsub
                    (.derefBox rfl rfl rfl hacc) hT hc hpchild
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs =>
                subst v
                obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                    hborrow, hpchild⟩ := hp.cml_step
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                  (hwf.sharedSubtype_refl hrchild rfl)
                  himage
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hrchild hvchild hw hl₀ hl hσc hsub
                    (.derefBox rfl rfl rfl hacc) hT hc hpchild
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                    himage hl₀ hw.1 hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead Γ _ :=
                  not_dead_of_live_le
                    (hwf.allLive_of_envRead hr).1 hle
                exact (hn hs.mutLoan_box_inv.1).elim
            | symbolicElim he ht hs | symbolicSubtype he ht hs
            | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                cases ht
            | lit hv ht => simp only [reduceCtorEq] at ht
            | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
            | cyclicResBorrow | activatedResBorrow | activatedResLoan
            | resLoanDeadRight | resBorrowRight
            | mutLoanRight | shrLoanRight =>
                simp_all only [reduceCtorEq]
            | fnPtr hfe =>
                subst hfe
                obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
                simp_all only [reduceCtorEq]
            | resBorrow hv hle hge hm hc hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_of_envRead hr).1 hle
                  (hs.constructor_resBorrow_dead hl₀ trivial)).elim
            | resLoan hv hge hle hc hs hm hb =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_of_envRead hr).2.2.1 hle
                  (hb.constructor_resLoan_dead rfl hl₀ trivial)).elim
            | cyclicResLoan hv hle hm hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_of_envRead hr).1 hle
                  (hs.constructor_mutLoan_dead rfl hl₀ trivial)).elim
        | mutLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | resBorrow =>
            obtain ⟨inner, he, hn, hs⟩ := hsub.box_source_viewRec hw.2
            cases he
        | resLoan α promise current β future =>
            obtain ⟨inner, he, hn, hs⟩ := hsub.box_source_viewRec hw.2
            have hsmall := BC.Value.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Value.accessHead_allLive hl₀
            rw [he] at hlb
            have hlcb := BC.Value.accessHead_LCv hw.1
            rw [he] at hlcb
            have hwb : BC.Value.WellFormedV D Δ.toBC _ := ⟨hlcb, (hn.wellFormedL_iff hwf.declsWf).mp hw.2⟩
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl hσc
                (.box rfl rfl hs) (.derefBox rfl rfl rfl hacc) hT hc hp
                (.derefBox rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hwb.1 hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | lit l | var x | tuple fields | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr =>
            obtain ⟨_, he, _⟩ := hsub.box_source (by intros; simp) (by intros; simp) (by intros; simp)
            cases he
    | derefMutBorrow hv hQ hPi hk hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | mutBorrow α promise inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | mutLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | resLoan α promise current β future =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | resBorrow α promise β future =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | shrLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | lit l | var x | tuple fields | box inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr =>
          -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
          sorry
    | derefSharedBorrow hv hQ hPi hk hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | shrBorrow α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | mutLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | resBorrow =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | resLoan α promise current β future =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | shrLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | lit l | var x | tuple fields | box inner | mutBorrow α promise inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr =>
          -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
          sorry
    | enterMutableLoan hv hd hQ hPi hacc =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | enterSharedLoan hv hk hQ hPi hacc =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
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
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | tuple initialFields =>
            obtain ⟨hlen, hfields⟩ := hsub.tuple_fields
            have hiInitial : i < initialFields.length := by omega
            have hwhole := hview
            cases hview with
            | @tuple _ _ _ values types hv ht hlenV hcomponents =>
              -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
            | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
            | botEnter hv hs | shrLoanLeft hv hs
            | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
                obtain ⟨e, child, hdesc⟩ :
                    ∃ e child, v.sharedPreparationChild = some (e, child) := by
                  subst v
                  exact ⟨_, _, rfl⟩
                have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
                have hpchild := hp.sharedPreparationChild hdesc (by simp)
                have hsize := Value.sharedPreparationChild_size hdesc
                have hvchild : SharedSubtypeVT D Δ Γ child (.tuple initialFields) := by
                  subst v
                  simp only [Value.sharedPreparationChild, Value.preparationChild,
                    Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                    hinv hrchild hvchild hw hl₀ hl hσc
                    hsub (.fieldTuple rfl hget rfl rfl hacc) hT hc hpchild
                    (.fieldTuple rfl hget rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs =>
                subst v
                obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                    hborrow, hpchild⟩ := hp.cml_step
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                  (hwf.sharedSubtype_refl hrchild rfl)
                  himage
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hrchild hvchild hw hl₀ hl hσc hsub
                    (.fieldTuple rfl hget rfl rfl hacc) hT hc hpchild
                    (.fieldTuple rfl hget rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                    himage hl₀ hw.1 hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead Γ _ :=
                  not_dead_of_live_le
                    (hwf.allLive_of_envRead hr).1 hle
                exact (hn hs.mutLoan_tuple_inv.1).elim
            | symbolicElim he ht hs | symbolicSubtype he ht hs
            | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                cases ht
            | lit hv ht => simp only [reduceCtorEq] at ht
            | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons | bot
            | cyclicResBorrow | activatedResBorrow | activatedResLoan
            | resLoanDeadRight | resBorrowRight
            | mutLoanRight | shrLoanRight =>
                simp_all only [reduceCtorEq]
            | fnPtr hfe =>
                subst hfe
                obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
                simp_all only [reduceCtorEq]
            | resBorrow hv hle hge hm hc hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_of_envRead hr).1 hle
                  (hs.constructor_resBorrow_dead hl₀ trivial)).elim
            | resLoan hv hge hle hc hs hm hb =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_of_envRead hr).2.2.1 hle
                  (hb.constructor_resLoan_dead rfl hl₀ trivial)).elim
            | cyclicResLoan hv hle hm hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_of_envRead hr).1 hle
                  (hs.constructor_mutLoan_dead rfl hl₀ trivial)).elim
        | mutLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | resBorrow =>
            obtain ⟨fields, he, hn, hs⟩ := hsub.tuple_source_viewRec hw.2
            cases he
        | resLoan α promise current β future =>
            obtain ⟨fields, he, hn, hs⟩ := hsub.tuple_source_viewRec hw.2
            have hsmall := BC.Value.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Value.accessHead_allLive hl₀
            rw [he] at hlb
            have hlcb := BC.Value.accessHead_LCv hw.1
            rw [he] at hlcb
            have hwb : BC.Value.WellFormedV D Δ.toBC _ := ⟨hlcb, (hn.wellFormedL_iff hwf.declsWf).mp hw.2⟩
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            have hsub' : BC.SharedSubtype D Δ.toBC Γ (.tuple fields) (.tuple currentFields) :=
              .tuple rfl rfl hs.length_eq
                (fun j hj => hs.get hj (by simpa only [hs.length_eq] using hj))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl hσc
                hsub' (.fieldTuple rfl hget rfl rfl hacc) hT hc hp
                (.fieldTuple rfl hget rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hwb.1 hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | lit l | var x | box inner | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr =>
            obtain ⟨_, he, _⟩ := hsub.tuple_source (by intros; simp) (by intros; simp) (by intros; simp)
            cases he
    | @fieldCons _ _ currentChild rootT rootN currentτs currentFields i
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
        have run {υs initialFields : List BC.Value}
            (hlenArgs : υs.length = currentτs.length)
            (hhead : ∀ j (hj : j < υs.length), BC.Compat D υs[j] currentτs[j])
            (hlen : initialFields.length = currentFields.length)
            (hfields : ∀ j (hj : j < initialFields.length),
              BC.SharedSubtype D Δ.toBC Γ initialFields[j] currentFields[j])
            (hctorBase : BC.SourceConstructorRefines D Γ τ₀ (.cons rootT rootN υs initialFields))
            (hvalid : ∀ Γ', τ₀.AllValidLifetimes Γ' →
              (BC.Value.cons rootT rootN υs initialFields).AllValidLifetimes Γ')
            (hfrozen : ∀ Γ', BCValueAllFrozenDeep Γ' τ₀ →
              BCValueAllFrozenDeep Γ' (.cons rootT rootN υs initialFields))
            (hvcons : SharedSubtypeVT D Δ Γ v (.cons rootT rootN υs initialFields)) :
            ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
              SharedSubtypeVT D Δ Γ w η ∧ BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
              BC.SharedSubtype D Δ.toBC Γ η
                (.cons rootT rootN currentτs (currentFields.set i σ₁)) ∧
              (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
              (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
              BC.SourceConstructorRefines D Γ τ₀ η := by
          have hbelow : BC.SharedSubtype D Δ.toBC Γ
              (.cons rootT rootN υs initialFields) τ₀ :=
            hctorBase.sharedSubtypeRec hwf.declsWf hw.2
          have hwe := hctorBase.wellFormedV hwf.declsWf hw
          have hle := hvalid Γ hl₀
          have hiInitial : i < initialFields.length := by omega
          have hwhole := hvcons
          cases hvcons with
          | cons hv ht hlenτ hh hlenV hcomponents =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
          | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
          | botEnter hv hs | shrLoanLeft hv hs
            | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
              obtain ⟨e, child, hdesc⟩ :
                  ∃ e child, v.sharedPreparationChild = some (e, child) := by
                subst v
                exact ⟨_, _, rfl⟩
              have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
              have hpchild := hp.sharedPreparationChild hdesc (by simp)
              have hsize := Value.sharedPreparationChild_size hdesc
              have hvchild : SharedSubtypeVT D Δ Γ child
                  (.cons rootT rootN υs initialFields) := by
                subst v
                simp only [Value.sharedPreparationChild, Value.preparationChild,
                  Option.some.injEq, Prod.mk.injEq] at hdesc
                obtain ⟨rfl, rfl⟩ := hdesc
                exact hs
              have hvold := SharedSubtypeVT.trans hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild) hvchild hbelow
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                  hinv hrchild hvold hw hl₀ hl hσc
                  hsub (.fieldCons rfl hget rfl rfl hacc) hT hc hpchild
                  (.fieldCons rfl hget rfl rfl hwrite₁)
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
              exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
          | cyclicMutLoan hv hm hs =>
              subst v
              obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                  hborrow, hpchild⟩ := hp.cml_step
              rw [Value.PreparationFuel] at hFuel
              obtain ⟨nextFuel, hnextFuel⟩ := hFuel
              have hsmall := nextFuel.isLt
              have hrchild := hborrow.append
                (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
              have himageCons :=
                hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
              have himage := BC.SharedSubtype.transRule himageCons hbelow
              have hvchild := SharedSubtypeVT.trans hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild)
                (hwf.sharedSubtype_refl hrchild rfl)
                himage
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported (hnextFuel hborrow)
                  hinv hrchild hvchild hw hl₀ hl hσc hsub
                  (.fieldCons rfl hget rfl rfl hacc) hT hc hpchild
                  (.fieldCons rfl hget rfl rfl hwrite₁)
              obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                  himage hl₀ hw.1 hprep hr₁ hv₁ hctor
              exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
          | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
              subst v
              have hn : ¬ BC.LftDead Γ _ :=
                not_dead_of_live_le
                  (hwf.allLive_of_envRead hr).1 hle
              exact (hn hs.mutLoan_cons_inv.1).elim
          | symbolicElim he ht hs | symbolicSubtype he ht hs
          | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
              cases ht
          | lit hv ht => simp only [reduceCtorEq] at ht
          | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
          | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
          | cyclicResBorrow | activatedResBorrow | activatedResLoan
          | resLoanDeadRight | resBorrowRight
          | mutLoanRight | shrLoanRight =>
              simp_all only [reduceCtorEq]
          | fnPtr hfe =>
              subst hfe
              obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
              simp_all only [reduceCtorEq]
          | resBorrow hv hle hge hm hc hs =>
              subst v
              exact (not_dead_of_live_le
                (hwf.allLive_of_envRead hr).1 hle
                (hs.constructor_resBorrow_dead (hvalid Γ hl₀) trivial)).elim
          | resLoan hv hge hle hc hs hm hb =>
              subst v
              exact (not_dead_of_live_le
                (hwf.allLive_of_envRead hr).2.2.1 hle
                (hb.constructor_resLoan_dead rfl (hvalid Γ hl₀) trivial)).elim
          | cyclicResLoan hv hle hm hs =>
              subst v
              exact (not_dead_of_live_le
                (hwf.allLive_of_envRead hr).1 hle
                (hs.constructor_mutLoan_dead rfl (hvalid Γ hl₀) trivial)).elim
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | cons U n υs fields =>
            obtain ⟨rfl, rfl, hargs, hfields⟩ := hsub.cons_components hwf.declsWf hw.2
            exact run hargs.length_eq
              (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
              hfields.length_eq
              (fun j hj => hfields.get hj (by simpa only [hfields.length_eq] using hj))
              (.refl _) (fun Γ' h => h) (fun Γ' h => h) hview
        | adt U βs υs =>
            obtain ⟨rfl, U_d, hd, hn, rfl, hargs, hfields⟩ :=
              hsub.folded_cons_components hwf.declsWf hw.2
            have hidx : 0 < U_d.constructors.length := by omega
            obtain ⟨⟨Ud, hUd, hα, _⟩, _⟩ := BC.Value.WellFormedV.adt_iff.mp hw
            cases hUd.unique hd
            have hexpand : BC.SharedSubtype D Δ.toBC Γ (.adt U βs υs)
                (.cons U 0 υs (U_d.fieldTypes 0 βs υs)) :=
              .adtStruct rfl rfl hd hα.symm hn rfl (fun j hj => .refl rfl)
                rfl rfl (fun j hj => .refl rfl)
            have hvcons := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hexpand
            obtain ⟨hb, ht, hlift⟩ :=
              (BC.SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
                (Γ := Γ) (c := 0) hwf.declsWf hd hidx hw.2
            exact run hargs.length_eq
              (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
              hfields.length_eq
              (fun j hj => hfields.get hj (by simpa only [hfields.length_eq] using hj))
              (.legacy (BC.ConstructorRefines.fold hd hidx)) hlift
              (fun Γ' h => h.constructor hwf.declsWf hd hidx hw.2) hvcons
        | mutLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | shrLoan α inner =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | resLoan α promise current β future =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | lit | var | mutBorrow | shrBorrow | box | tuple | bot | resBorrow | fnPtr =>
            have hh := sharedAdtHead_back hsub rfl
            cases hh
termination_by (Q.length, fuel, sizeOf τ₀ + sizeOf σ + sizeOf v, reservedInitialRank τ₀)
decreasing_by
  all_goals
    remove_invImage_assumptions
    try clear hco hwholeAccess hwhole
    subst_vars
    simp_all only [Value.sharedPreparationChild, Value.preparationChild, Option.some.injEq, Prod.mk.injEq]
    try simp at hsmall
    simp_wf
    simp only [reservedInitialRank]
    first
    | apply Prod.Lex.left; omega
    | apply Prod.Lex.right; apply Prod.Lex.left; omega
    | apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega
    | apply Prod.Lex.right; apply Prod.Lex.right; apply natPairLex_of_le <;> omega

private theorem shared_access_preparation_fuel
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option BC.LftVar)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ) (hσc : σ.LCv [])
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η,
      MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  obtain ⟨Ω₁, w, η, hprep, hr₁, hrest⟩ :=
    shared_access_preparation_fuel_supported hFuel
      hinv hr hview hw hl₀ hl hσc hsub hacc hT hc hp hwrite
  exact ⟨Ω₁, w, η, hprep.preparation, hr₁, hrest⟩

theorem shared_access_preparation_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option BC.LftVar)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel_supported hFuel
    hinv hr hview hw hl₀ hl hl.toLCv hsub hacc hT hc hp hwrite

theorem shared_access_preparation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option BC.LftVar)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel hFuel
    hinv hr hview hw hl₀ hl hl.toLCv hsub hacc hT hc hp hwrite

end BorrowCheck.LLBCA

end
