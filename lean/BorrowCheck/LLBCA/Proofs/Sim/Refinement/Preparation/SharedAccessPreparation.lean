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
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA


/-- Place evaluation stops at a function pointer: it has no projection. -/
private theorem PlaceEval.fnPtr_inv {Γ : LftCtx} {Ω : Env} {π π' : Path} {f : String}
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
  | fieldTuple hv | fieldAdt hv | enterGhost hv => cases hv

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
  obtain ⟨inner, he, hs⟩ := h.box_source (by intros; simp) (by intros; simp) (by intros; simp)
  cases he
  exact hs

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.box τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.box τ) := by
  exact ⟨h.mutLoan_dead_of_fields (kind := 0) rfl,
    .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.box τ)) :
    BC.SharedSubtype D Δ Γ σ (.box τ) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem toFree?_some_free (a : Lifetime) :
    BC.LftVar.toFree? (some (BC.LftVar.free a)) = some a := rfl

private theorem liveOptV_not_dead {Γ : BC.LftCtx} {a : Lifetime}
    (h : BC.LftLiveOptV Γ (some (BC.LftVar.free a))) : ¬ BC.LftDead Γ (some a) :=
  fun hd => hd.not_live (BC.LftLiveOptV_free.mp h)

private theorem PlaceEval.box_step
    {Γ : LftCtx} {Ω : Env} {pre π : Path} {child out : Value} {Q : Projs}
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
  | ifThenElse hv hp | enterGhost hv hp => cases hv

/- Targets of a shared subtyping from a conditional type: conditionals, bottoms,
   ended borrows, and loan wrappers around such targets. -/
private def conditionalReach (Γ : BC.LftCtx) : BC.Value → Prop
  | .ifThenElse .. | .bot _ => True
  | .mutBorrow α _ _ | .shrBorrow α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | .resBorrow _ _ β _ => BC.LftDead Γ (BC.LftVar.toFree? β)
  | .mutLoan α inner => BC.LftDead Γ (BC.LftVar.toFree? α) → conditionalReach Γ inner
  | .shrLoan _ inner => conditionalReach Γ inner
  | .resLoan α _ _ β future =>
      BC.LftDead Γ (BC.LftVar.toFree? α) ∧
        (BC.LftDead Γ (BC.LftVar.toFree? β) → conditionalReach Γ future)
  | _ => False

private theorem conditionalReach_forward
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) : conditionalReach Γ v → conditionalReach Γ w := by
  have hₘ : BC.SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : BC.LftSet) = Α at hₘ
  induction hₘ using BC.SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun hc => ih₁ (ih₀ hc)
  | literalValue hs ht => subst hs; exact fun hc => hc.elim
  | mutBorrow hs ht hge hp hi ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hd => hd.leDead hge
  | shrBorrow hs ht hge hi ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hd => hd.leDead hge
  | mutLoan hs ht hle hi ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hc hd => ih (hc (hd.leDead hle))
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      exact ih
  | resBorrow hs ht hα hβ hp hf ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hd => hd.leDead hβ
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact id
  | resBorrowRight hs ht =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact id
  | sharedResLoan hs ht hα hβ hp _ hf ihc ihf =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hr => ⟨hr.1.leDead hα, fun hd => ihf (hr.2 (hd.leDead hβ))⟩
  | sharedResLoanActivate hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hr => hr.2
  | resLoanDeadRight hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hr => ⟨hd, hr⟩
  | box hs ht | tuple hs ht | adt hs ht | cons hs ht | consAdt hs ht | adtStruct hs ht
  | symbolicElim hs ht | symbolicSubtype hs ht =>
      subst hs
      exact fun hc => hc.elim
  | fnPtr _ _ hv₀ =>
      obtain ⟨_, _, _, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes hv₀
      exact fun hc => hc.elim
  | sharedBot hs ht =>
      subst ht
      exact fun _ => trivial
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hc => ih (hc hd)
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | sharedMutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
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

  | shrLoanSubsumed hs ht _ _ hi ih =>
      subst hs; subst ht
      exact ih
  | shrLoanDeadLeft hs ht _ hi ih =>
      subst hs; subst ht
      exact ih
  | mutLoanSame hs ht hi ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      intro hc hd
      exact ih hc
  | mutLoanRight hs ht hi _ ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      intro hc hd
      rw [BC.LftCtx.kill_eq_of_dead hd] at ih
      exact ih hc
  | bot hs ht _ =>
      subst ht
      exact fun _ => trivial
  | resLoanActivate hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hr => hr.2
  | resLoan hs ht hα hβ hp hc hf _ ihc ihf =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun hr => ⟨hr.1.leDead hα, fun hd => ihf (hr.2 (hd.leDead hβ))⟩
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
      subst hv
      intro hl hc
      simp only [conditionalReach, toFree?_some_free] at hc
      exact (hc.not_live (BC.LftLiveOptV_free.mp hl.unfoldStep.1)).elim
  | enterMutableLoan hv hd hps hps' hi ih =>
      subst hv
      intro hl hc
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift] at hc
      exact ih hl.unfoldStep.2 (hc hd)
  | enterSharedLoan hv hk hps hps' hi ih =>
      subst hv
      exact fun hl hc => ih hl.unfoldStep.2 hc
  | @enterReservedLoan _ _ _ _ _ α _ _ _ _ _ _ hv hlive =>
      subst hv
      intro hl hc
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift] at hc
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
    {α : Option Lifetime} {β : Lifetime} {promise promise' σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α promise σ) (.mutBorrow (some β) promise' τ)) :
    BC.LftGe Γ α (some β) ∧ BC.SharedSubtype D Δ Γ promise' promise ∧
      BC.SharedSubtype D Δ Γ σ τ := by
  obtain ⟨a, p, inner, he, hg, hc, hs⟩ :=
    h.mutBorrow_source (fun hd => hd.not_live hl) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp)
  injection he with h₁ h₂ h₃
  rw [eq_comm, BC.LftVar.some_free_eq_monadLift] at h₁
  subst h₁ h₂ h₃
  exact ⟨hg, hc, hs⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  classical
  have hd : ¬ BC.LftDead Γ (some β) := fun hd => hd.not_live hl
  exact ⟨h.mutLoan_dead_of_fields (kind := 2) (β := some β) (fields := [τ])
    (by simp only [BC.accessFields, toFree?_some_free, ↓reduceIte, hd]),
    .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.shrBorrow α σ) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ α (some β) ∧ BC.SharedSubtype D Δ Γ σ τ := by
  obtain ⟨a, inner, he, hg, hs⟩ := h.shrBorrow_source (fun hd => hd.not_live hl)
    (by intros; simp) (by intros; simp) (by intros; simp)
  injection he with h₁ h₂
  rw [eq_comm, BC.LftVar.some_free_eq_monadLift] at h₁
  subst h₁ h₂
  exact ⟨hg, hs⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.shrBorrow (some β) τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.shrBorrow (some β) τ) := by
  classical
  have hd : ¬ BC.LftDead Γ (some β) := fun hd => hd.not_live hl
  exact ⟨h.mutLoan_dead_of_fields (kind := 3) (β := some β) (fields := [τ])
    (by simp only [BC.accessFields, toFree?_some_free, ↓reduceIte, hd]),
    .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Value}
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
    {α : Option Lifetime} {σ : BC.Value} {types : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.tuple types)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  exact ⟨h.mutLoan_dead_of_fields (kind := 1) rfl,
    .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_tuple_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {types : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.tuple types)) :
    BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) := by
  exact ⟨h.mutLoan_cons_dead, .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h⟩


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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω Ω₁ : Env}
    {pre : Path} {v w : Value} {initial base refined target : BC.Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ Γ m v initial)
    (hw : initial.WellFormedV D Δ.toBC) (hl : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hb : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base refined)
    (hr₁ : EnvRead Ω₁ pre w) (hnew : SharedSubtypeVT D Δ Γ m w refined)
    (ht : BC.SharedSubtype D Δ.toBC Γ refined target) :
    ∃ η, SharedSubtypeVT D Δ Γ m w η ∧
      BC.SharedSubtype D Δ.toBC Γ η initial ∧ BC.SharedSubtype D Δ.toBC Γ η target ∧
      (∀ Γ', initial.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' initial → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ initial η :=
  hprep.source_initial_pullback hinv hm hr hold hw hl hlb hb hctor hr₁ hnew ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Pull the ORIGINAL selected constructor write through a supported initial
    view. `Q` is the program projection list; `Pi` is the independently
    selected BC write path. Neither an access through the old initial nor a
    bound from the new current view to that initial is assumed.

    The output carries actual target read/support and preserves lifetime and
    deep-frozen support relative to this particular original initial view. -/
private theorem shared_access_preparation_fuel_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value} {ηs_v : List Lifetime}
    {γs : List (Option Lifetime)}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ m v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ) (hσc : σ.LCv [])
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs ηs_v) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs γs)) σ') :
    ∃ Ω₁ w η,
      Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ m w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  -- TODO(exadt-w3): the shared access preparation must be redone for the moded
  -- shared subtyping: (1) inversion of `SharedSubtypeVT` in a live shared mode `m`
  -- gains the `-Exists` and `-View` cases (SharedSubtype-MutableBorrow-Exists, …,
  -- SharedSubtype-ADT-View); (2) the shared-borrow/loan links of `Env.WellFormed`
  -- (`sbToSl`, the shared-borrow view) are now EXTENDED subtypings in
  -- `shared-exists(α₀)`, while the BC preparation certificates used here
  -- (`SharedSubtype.initial_access`, `live_reserved_source`, `live_reserved_current`,
  -- `constructor_common_refinement_of_subtype`, `SourceConstructorRefines.pullback`) are
  -- PLAIN (certificate migration, item 4 of the exadt plan); (3) the selected constructor
  -- write instantiates the existential lifetimes with `γs` (Eval-Match: InstExists before
  -- the refinement), and `prepare_shared_constructor_supported` only covers constructors
  -- without existential lifetimes. The proof before the migration is in git (HEAD).
  sorry

private theorem shared_access_preparation_fuel
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value} {ηs_v : List Lifetime}
    {γs : List (Option Lifetime)}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ m v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ) (hσc : σ.LCv [])
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs ηs_v) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs γs)) σ') :
    ∃ Ω₁ w η,
      MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ m w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  obtain ⟨Ω₁, w, η, hprep, hr₁, hrest⟩ :=
    shared_access_preparation_fuel_supported hFuel
      hinv hm hr hview hw hl₀ hl hσc hsub hacc hT hc hp hwrite
  exact ⟨Ω₁, w, η, hprep.preparation, hr₁, hrest⟩

theorem shared_access_preparation_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value} {ηs_v : List Lifetime}
    {γs : List (Option Lifetime)}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ m v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs ηs_v) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs γs)) σ') :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ m w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel_supported hFuel
    hinv hm hr hview hw hl₀ hl hl.toLCv hsub hacc hT hc hp hwrite

theorem shared_access_preparation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value} {ηs_v : List Lifetime}
    {γs : List (Option Lifetime)}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ m v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs ηs_v) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs γs)) σ') :
    ∃ Ω₁ w η, MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ m w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel hFuel
    hinv hm hr hview hw hl₀ hl hl.toLCv hsub hacc hT hc hp hwrite

end BorrowCheck.LLBCA

end
