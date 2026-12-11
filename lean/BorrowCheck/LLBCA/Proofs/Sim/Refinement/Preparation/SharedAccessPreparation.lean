module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.PendingCurrentPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicReservedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SharedCorePrefix
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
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
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.WellFormed.deadMutBorrow_dead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).WellFormed D Δ Γ Α allow) :
    BC.LftDead Γ α := by
  cases v? with
  | none => exact h.2.1
  | some _ => exact h.2.1

private theorem Value.WellFormed.deadShrBorrow_dead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {v? : Option Value}
    (h : (Value.deadShrBorrow α τ₀ τ v?).WellFormed D Δ Γ Α allow) :
    BC.LftDead Γ α := by
  cases v? with
  | none => exact h.1
  | some _ => exact h.1


/-- Place evaluation stops at a function pointer: it has no projection. -/
private theorem PlaceEval.fnPtr_inv {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} {P : Projs}
    {k : Capa} {w : Value}
    (h : PlaceEval Γ Ω π (.fnPtr f τs τ_fn τ_fn_0) P k w π') :
    P = [] ∧ w = .fnPtr f τs τ_fn τ_fn_0 := by
  cases h with
  | base hP hv => exact ⟨hP, hv⟩
  | ifThenElse hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
  | derefPinnedMutBorrow hv
  | derefShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
  | cyclicMutLoan hv | enterVirtualBottom hv | enterActivatedResBorrow hv
  | enterDeadMutBorrow hv | enterDeadShrBorrow hv
  | cyclicResBorrow hv | enterReservedLoan hv | enterActivatedResLoan hv
  | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv

private theorem BC.Ty.Write.nil_output
    {σ new out : BC.Ty} (h : BC.Ty.Write σ [] new out) : out = new :=
  h.nil_inv

private theorem BC.Ty.Write.mutLoan_output
    {α : Option Lifetime} {σ new out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.mutLoan α σ) (.loan :: Pi) new out) :
    ∃ σ', out = .mutLoan α σ' ∧ BC.Ty.Write σ Pi new σ' :=
  h.cons_inv

private theorem BC.Ty.Write.shrLoan_output
    {α : Option Lifetime} {σ new out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.shrLoan α σ) (.loan :: Pi) new out) :
    ∃ σ', out = .shrLoan α σ' ∧ BC.Ty.Write σ Pi new σ' :=
  h.cons_inv

private theorem _root_.BorrowCheck.BC.SharedSubtype.box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {σ τ : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.box σ) (.box τ)) :
    BC.SharedSubtype D Δ Γ σ τ := by
  obtain ⟨inner, he, hs⟩ := h.box_source (by intros; simp) (by intros; simp) (by intros; simp)
  cases he
  exact hs

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.box τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.box τ) := by
  exact ⟨h.mutLoan_dead_of_fields (kind := 0) rfl,
    BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.box τ)) :
    BC.SharedSubtype D Δ Γ σ (.box τ) := by
  exact BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) h

private theorem toFree?_some_free (a : Lifetime) :
    BC.LftVar.toFree? (some (BC.LftVar.free a)) = some a := rfl

private theorem liveOptV_not_dead {Γ : BC.LftCtx} {a : Lifetime}
    (h : BC.LftValidV Γ (some (BC.LftVar.free a))) : ¬ BC.LftDead Γ (some a) :=
  fun hd => hd.not_live (BC.LftValidV_free.mp h)

private theorem PlaceEval.box_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {child out : Value} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.box child) (.deref :: Q) .immut out π) :
    PlaceEval Γ Ω (pre ++ [PathElem.deref]) child Q .immut out π := by
  cases h with
  | derefBox hv hQ hp => cases hv; cases hQ; exact hp
  | base hQ hout => cases hQ
  | derefMutBorrow hv hQ hk hp | derefMutBorrowDerefCapa hv hQ hk hle hp
  | derefPinnedMutBorrow hv hQ hk hp | derefShrBorrow hv hl hk hp
  | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterActivatedResBorrow hv hp | cyclicResBorrow hv hl hQ hk hp
  | enterReservedLoan hv hk hp | enterActivatedResLoan hv hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | fieldVariants hv hi hQ hp | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp
  | ifThenElse hv hp => cases hv

/- Targets of a shared subtyping from a conditional type: conditionals, bottoms,
   ended borrows, and loan wrappers around such targets. -/
private def conditionalReach (Γ : BC.LftCtx) : BC.Ty → Prop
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
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Ty}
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
  | mutBorrowDeadRight hs ht hd _ _ _ | shrBorrowDeadRight hs ht hd _ _
  | sharedMutBorrowDeadRight hs ht hd _ | sharedShrBorrowDeadRight hs ht hd _ =>
      subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      exact fun _ => hd
  | box hs ht | tuple hs ht | adt hs ht | cons hs ht | consAdt hs ht | adtStruct hs ht
  | symbolicElim hs ht | symbolicSubtype hs ht | variants hs ht | variantsCons hs ht
  | variantsAdt hs ht =>
      subst hs
      exact fun hc => hc.elim
  | consVariants hs ht =>
      subst hs
      exact fun hc => hc.elim
  | fnPtr _ _ hv₀ =>
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₀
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
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift]
      intro hc hd
      exact ih hc
  | mutLoanRightForget hs ht hi _ ih =>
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
    {Γ : BC.LftCtx} {σ leaf : BC.Ty} {Q : Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (ha : BC.Ty.PlaceProj Γ σ Q k leaf Pi) :
    σ.ValidLifetimes Γ → conditionalReach Γ σ → conditionalReach Γ leaf := by
  induction ha with
  | base hps he hps' =>
      subst he
      exact fun _ hc => hc
  | derefBox hv | fieldTuple hv | fieldCons hv =>
      subst hv
      exact fun _ hc => hc.elim
  | derefMutBorrow hv | derefShrBorrow hv =>
      subst hv
      intro hl hc
      simp only [conditionalReach, toFree?_some_free] at hc
      exact (hc.not_live (BC.LftValidV_free.mp hl.unfoldStep.1)).elim
  | enterMutLoan hv hd hps hps' hi ih =>
      subst hv
      intro hl hc
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift] at hc
      exact ih hl.unfoldStep.2 (hc hd)
  | enterShrLoan hv hk hps hps' hi ih =>
      subst hv
      exact fun hl hc => ih hl.unfoldStep.2 hc
  | @enterResLoan _ _ _ _ _ α _ _ _ _ _ _ hv hlive =>
      subst hv
      intro hl hc
      simp only [conditionalReach, BC.LftVar.toFree?_monadLift] at hc
      cases α with
      | none => exact hlive.elim
      | some α => exact (hlive.not_dead hc.1).elim

/-- A BC access through a shared view of a conditional type never reaches a match target. -/
private theorem conditional_access_not_adt
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {s : SymbolicId}
    {left right σ : BC.Ty} {Q : Projs} {k : BC.Capa} {Pi : BC.PathElems}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty}
    (hsub : BC.SharedSubtype D Δ Γ (.ifThenElse s left right) σ)
    (hl : σ.ValidLifetimes Γ) (ha : BC.Ty.PlaceProj Γ σ Q k τ_p Pi)
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n) : False := by
  have h := conditionalReach_access ha hl (conditionalReach_forward hsub trivial)
  rcases htgt with ⟨αs, τs, rfl, -⟩ | ⟨τs, W, υs, rfl, -, -⟩
  · exact h
  · exact h

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise promise' σ τ : BC.Ty}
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
    {α : Option Lifetime} {β : Lifetime} {promise σ τ : BC.Ty}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  classical
  have hd : ¬ BC.LftDead Γ (some β) := fun hd => hd.not_live hl
  exact ⟨h.mutLoan_dead_of_fields (kind := 2) (β := some β) (fields := [τ])
    (by simp only [BC.accessFields, toFree?_some_free, ↓reduceIte, hd]),
    BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise σ τ : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.mutBorrow (some β) promise τ)) :
    BC.SharedSubtype D Δ Γ σ (.mutBorrow (some β) promise τ) := by
  exact BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Ty}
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
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Ty}
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.shrBorrow (some β) τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.shrBorrow (some β) τ) := by
  classical
  have hd : ¬ BC.LftDead Γ (some β) := fun hd => hd.not_live hl
  exact ⟨h.mutLoan_dead_of_fields (kind := 3) (β := some β) (fields := [τ])
    (by simp only [BC.accessFields, toFree?_some_free, ↓reduceIte, hd]),
    BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_shrBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {σ τ : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.shrBorrow (some β) τ)) :
    BC.SharedSubtype D Δ Γ σ (.shrBorrow (some β) τ) := by
  exact BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.tuple_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {vs ws : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.tuple vs) (.tuple ws)) :
    ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), BC.SharedSubtype D Δ Γ vs[i] ws[i] := by
  obtain ⟨fields, he, hn, hs⟩ := h.tuple_source (by intros; simp) (by intros; simp) (by intros; simp)
  cases he
  exact ⟨hn, hs⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_tuple_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {types : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.tuple types)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  exact ⟨h.mutLoan_dead_of_fields (kind := 1) rfl,
    BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_tuple_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {types : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.tuple types)) :
    BC.SharedSubtype D Δ Γ σ (.tuple types) := by
  exact BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {T : String} {n : Nat}
    {τs fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) := by
  exact ⟨h.mutLoan_cons_dead, BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩


private def reservedInitialRank : BC.Ty → Nat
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
    {pre : Path} {v w : Value} {initial base refined target : BC.Ty}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v initial)
    (hw : initial.WellFormedV D Δ.toBC) (hl : initial.ValidLifetimes (Env.hctx Γ Ω))
    (hlb : base.ValidLifetimes (Env.hctx Γ Ω))
    (hb : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) initial base)
    (hctor : BC.SourceConstructorRefines D (Env.hctx Γ Ω) base refined)
    (hr₁ : EnvRead Ω₁ pre w) (hnew : SharedSubtypeVT D Δ (Env.hctx Γ Ω) w refined)
    (ht : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) refined target) :
    ∃ η, SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η initial ∧ BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η target ∧
      (∀ Γ', initial.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' initial → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) initial η :=
  hprep.source_initial_pullback hinv hr hold hw hl hlb hb hctor hr₁ hnew ht

/-- A match target is a constructor refinement of its constructor view. -/
private theorem _root_.BorrowCheck.BC.Ty.MatchTarget.refines {D : BC.DeclCtx} {T : String}
    {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty} (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) :
    BC.ConstructorRefines D τ_p τ_n := by
  rcases htgt with ⟨αs, τs, rfl, rfl, hex⟩ | ⟨τs, W, υs, rfl, hlk, rfl⟩
  · exact BC.ConstructorRefines.fold hT hc hex
  · exact BC.ConstructorRefines.variants_refl hlk

/-- The constructor refinement of a match target refines no reservation view. -/
private theorem _root_.BorrowCheck.BC.Ty.MatchTarget.refines_resStable {D : BC.DeclCtx}
    {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty}
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n) (hT : D.HasTypeDecl T T_d) :
    BC.ResStable D Γ τ_p τ_n := by
  rcases htgt with ⟨αs, τs, rfl, rfl, -⟩ | ⟨τs, W, υs, rfl, hlk, rfl⟩
  · exact BC.ResStable.fold hT
  · exact BC.ResStable.variants_refl hlk

/-- Base case of the shared match preparation: the leaf is exposed to its constructor,
    and the write is pulled back to a constructor refinement of the initial view. -/
private theorem shared_access_preparation_target_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {τ₀ τ_p τ_n : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.ValidLifetimes (Env.hctx Γ Ω)) (hl : τ_p.ValidLifetimes (Env.hctx Γ Ω))
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ_p)
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v [] .immut out π) (hleaf : out.ConsLeaf T c) :
    ∃ Ω₁ w η,
      Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ_n ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  have hwF := hview.wellFormedWF hwf.declsWf hvw
  have hfold := SharedSubtypeVT.trans hwf.declsWf hvw hview hsub
  obtain ⟨Ω₁, w, hprep, hr₁, hcons, hi, hbc⟩ :=
    Call.prepare_shared_constructor_supported_target hinv hp hleaf hr hT htgt hfold
  obtain ⟨w', hr', hold⟩ :=
    hprep.preparation.shared_observation_le hinv (BC.Ctx.Le.refl _) hr hview
  cases hr'.det hr₁
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  obtain ⟨η, hctor, hres, hv, ht⟩ := hold.constructor_pullback
    hwf₁ (hprep.refinement.hctx_eq hwf.declsWf) hi.borrowDepAcyclic hr₁ hw hl₀ hl
    ((hsub.closed_iff hwf.declsWf).mp hw.closed) hsub
    (htgt.refines hT hc) (htgt.refines_resStable hT) hcons
  obtain ⟨hvalid, hfrozen⟩ := hctor.initial_supportRec hwf.declsWf hw
  exact ⟨Ω₁, w, η, hprep, hr₁, hv, hctor.sharedSubtypeRec hwf.declsWf hwF,
    ht, hvalid, hfrozen, .legacy hctor hres⟩

/-- A set of variants below a constructor view `σ`: its only variant is the one of
    that constructor, and the value is seen at that variant's constructor view, a
    source constructor refinement of the set (the inputs of the field case of the
    shared match preparation). -/
private theorem variants_below_cons_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    {T' rootT : String} {rootN : Nat} {τs' currentτs currentFields : List BC.Ty}
    {V' : List (Option (List BC.Ty))}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hΓ : Env.hctx Γ Ω = Γ) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ v (.variants T' τs' V'))
    (hw : (BC.Ty.variants T' τs' V').WellFormedV D Δ.toBC)
    (hwF : (BC.Ty.variants T' τs' V').WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ (.variants T' τs' V')
      (.cons rootT rootN currentτs currentFields)) :
    ∃ fs, T' = rootT ∧ List.Forall₂ (BC.Compat D) τs' currentτs ∧
      List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) fs currentFields ∧
      BC.SourceConstructorRefines D Γ (.variants T' τs' V') (.cons T' rootN τs' fs) ∧
      (∀ Γ', (BC.Ty.variants T' τs' V').ValidLifetimes Γ' →
        (BC.Ty.cons T' rootN τs' fs).ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' (.variants T' τs' V') →
        BCValueAllFrozenDeep Γ' (.cons T' rootN τs' fs)) ∧
      SharedSubtypeVT D Δ Γ v (.cons T' rootN τs' fs) := by
  obtain ⟨hT', hargs, hnone, hfields⟩ := hsub.variants_cons_components hwf.declsWf hwF
  obtain ⟨m, hm⟩ : ∃ m, BC.Variants.lookup V' m ≠ none := by
    by_contra hall
    simp only [ne_eq, not_exists, not_not] at hall
    exact hwf.no_empty_variants_view hacyc hr (hΓ ▸ hview) hall
  obtain rfl : m = rootN := by
    by_contra hne
    exact hm (hnone m hne)
  obtain ⟨fs, hfs⟩ := Option.ne_none_iff_exists'.mp hm
  obtain ⟨-, ⟨T_d, hd, -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwF.toL
  have hsingle : BC.SharedSubtype D Δ.toBC Γ (.variants T' τs' V') (.cons T' m τs' fs) :=
    .variantsCons rfl rfl hd hlenV.symm rfl (fun _ _ => BC.Compat.reflOld rfl) hfs hnone rfl
      (fun _ _ => .refl)
  have hctor := BC.ConstructorRefines.variants_refl (D := D) (T := T') (τs := τs') hfs
  obtain ⟨hvalid, hfrozen⟩ := hctor.initial_supportRec hwf.declsWf hw
  exact ⟨fs, hT', hargs, hfields fs hfs, .legacy hctor (.variants_refl hfs), hvalid, hfrozen,
    SharedSubtypeVT.trans hwf.declsWf
      (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hsingle⟩

/-- Last step of the field case of the shared match preparation: the prepared field
    is put back into the constructor view of the initial view. -/
private theorem shared_field_cons_finish
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω Ω₁ : Env} {pre : Path}
    {root : Value} {τ₀ η σ₁ : BC.Ty} {rootT : String} {rootN i : Nat}
    {υs currentτs initialFields currentFields : List BC.Ty}
    (hD : D.WellFormed) (hwF : τ₀.WellFormed D Δ.toBC)
    (hlenArgs : υs.length = currentτs.length)
    (hhead : ∀ j (hj : j < υs.length), BC.Compat D υs[j] currentτs[j])
    (hlen : initialFields.length = currentFields.length)
    (hfields : ∀ j (hj : j < initialFields.length),
      BC.SharedSubtype D Δ.toBC Γ initialFields[j] currentFields[j])
    (hctorBase : BC.SourceConstructorRefines D Γ τ₀ (.cons rootT rootN υs initialFields))
    (hvalid : ∀ Γ', τ₀.ValidLifetimes Γ' →
      (BC.Ty.cons rootT rootN υs initialFields).ValidLifetimes Γ')
    (hfrozen : ∀ Γ', BCValueAllFrozenDeep Γ' τ₀ →
      BCValueAllFrozenDeep Γ' (.cons rootT rootN υs initialFields))
    (hiInitial : i < initialFields.length)
    (hprep : Call.SupportedMatchPreparation D Δ Γp Ω Ω₁) (hrroot : EnvRead Ω₁ pre root)
    (hvroot : SharedSubtypeVT D Δ Γ root (.cons rootT rootN υs (initialFields.set i η)))
    (ht : BC.SharedSubtype D Δ.toBC Γ η σ₁)
    (hv : ∀ Γ', initialFields[i].ValidLifetimes Γ' → η.ValidLifetimes Γ')
    (hf : ∀ Γ', BCValueAllFrozenDeep Γ' initialFields[i] → BCValueAllFrozenDeep Γ' η)
    (hctor : BC.SourceConstructorRefines D Γ initialFields[i] η) :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γp Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
      SharedSubtypeVT D Δ Γ w η ∧ BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η
        (.cons rootT rootN currentτs (currentFields.set i σ₁)) ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hown :
      BC.Ty.PlaceProj Γ (.cons rootT rootN υs initialFields) [.consField rootT rootN i] .immut
        initialFields[i] [.field i] :=
    .fieldConsOld rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.baseOld rfl rfl rfl)
  have hownWrite :
      BC.Ty.Write (.cons rootT rootN υs initialFields) [.field i] η
        (.cons rootT rootN υs (initialFields.set i η)) :=
    .fieldConsOld rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.emptyOld rfl rfl)
  obtain ⟨hlift, hfreeze⟩ := hown.write_initial_support hownWrite hv hf
  have htarget : BC.SharedSubtype D Δ.toBC Γ
      (.cons rootT rootN υs (initialFields.set i η))
      (.cons rootT rootN currentτs (currentFields.set i σ₁)) :=
    .cons rfl rfl hlenArgs hhead (by simpa using hlen) (BC.SharedSubtype.set_pair hlen
        hfields ht)
  have hctor' := hctorBase.trans (hctor.cons_set hiInitial)
  exact ⟨Ω₁, root, _, hprep, hrroot, hvroot,
    hctor'.sharedSubtypeRec hD hwF, htarget,
    fun Γ' h => hlift Γ' (hvalid Γ' h),
    fun Γ' h => hfreeze Γ' (hfrozen Γ' h), hctor'⟩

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
    {τ₀ σ σ' : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {τ_p τ_n : BC.Ty} {out : Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.ValidLifetimes (Env.hctx Γ Ω)) (hl : σ.ValidLifetimes (Env.hctx Γ Ω)) (hσc : σ.LCv [])
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ)
    (hacc : BC.Ty.PlaceProj (Env.hctx Γ Ω) σ Q .immut τ_p Pi)
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v Q .immut out π) (hleaf : out.ConsLeaf T c)
    (hwrite : BC.Ty.Write σ Pi τ_n σ') :
    ∃ Ω₁ w η,
      Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η σ' ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf.not_live
  have hwfH : Env.WellFormedAndLive D Δ (Env.hctx Γ Ω) Ω := hwf.hctx_self hX
  have hwF : τ₀.WellFormed D Δ.toBC :=
    hview.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
  have hnoConditional : ∀ s left right, τ₀ ≠ .ifThenElse s left right := by
    intro s left right he
    subst τ₀
    exact conditional_access_not_adt hsub hl hacc htgt
  by_cases hready : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ'
  · exact ⟨Ω, v, τ₀, .refl Ω, hr, hview, .refl, hready,
      fun Γ' h => h, fun Γ' h => h, .refl τ₀⟩
  · cases hacc with
    | enterResLoan hv hlive hk hQ hPi hacc =>
        subst σ; subst Q; subst Pi
        rename_i pσ cσ fσ aσ bσ Q Pi
        cases aσ with
        | none => cases hlive
        | some aσ =>
            have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hwholeAccess : BC.Ty.PlaceProj (Env.hctx Γ Ω) (.resLoan (some aσ) pσ cσ bσ fσ) Q .immut
                τ_p (.loan :: Pi) :=
              .enterResLoanOld rfl hlive hk rfl rfl hacc
            have hco : BC.AccessCoherent D Δ.toBC (Env.hctx Γ Ω) τ₀ :=
              hwf.accessCoherent_hctx hX hinv.borrowDepAcyclic hr hview
            obtain ⟨aσ', haσ, hliveσ⟩ := BC.LftLiveOpt.iff_exists.mp hlive
            cases haσ
            rcases hsub.live_reserved_source hwf.declsWf hliveσ with hrl | hml | hsl
            · obtain ⟨a, p, initial, b, f, rfl⟩ := hrl
              cases b with
              | none =>
                  have hh := BC.Ty.WellFormedV.resLoan_iff.mp hw
                  have ha₀ := hco.resLoan_empty_observer_var hl₀ hh.2.2.2.2.2.1
                  obtain rfl : a = none := by
                    cases a with
                    | none => rfl
                    | some a => simp at ha₀
                  have hn : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.resLoan none p initial none f) f :=
                    (BC.InitialLoanPath.resLoan rfl (.emptyDead rfl) (.refl rfl)).toShared hwF
                  have hback : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) f (.resLoan none p initial none f) :=
                    BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl))
                      (.resLoanDeadRight (β := none) rfl rfl
                        (by decide : BC.SubtypeMode.shared ≠ .fnptr) (.emptyDead rfl) hh.1
                        (hh.1.symm.trans hh.2.1))
                  have hvf := hview.trans hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hn
                  obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                    shared_access_preparation_fuel_supported hFuel hinv hr hvf hh.2.2.2.2.1
                      hl₀.unfoldStep.2.2.2.2 hl hσc (BC.SubtypeM.trans hback hsub) hwholeAccess htgt hT hc hp hleaf hwrite
                  obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀
                    hl₀.unfoldStep.2.2.2.2 hn hctor hr₁ hv₁ ht
                  exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
              | some b =>
                  have hbn : ¬ BC.LftDead (Env.hctx Γ Ω) (some b) :=
                    fun hd => hd.not_live (BC.LftValidV_free.mp hl₀.unfoldStep.2.1)
                  obtain ⟨hα, hβ, hpromise, hcurrent, hfuture⟩ :=
                    hsub.live_reserved_current hwf.declsWf hliveσ hbn
                  obtain ⟨a, rfl, hla⟩ := hα.live_right _ rfl hliveσ
                  have hwhole := hview
                  cases hview with
                  | resLoan he ha hb hp₀ hvchild hm hbase =>
                      subst v
                      rename_i child storedPromise promiseView currentView storedFuture futureView
                        suffix res vis ℓ a₀ b₀ α αView β βView
                      obtain ⟨view, hmem, ha₀, hb₀, hp₁, hchildView, hf₁⟩ :=
                        hwhole.pending_current hwf.declsWf
                          (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
                          (hwf.allLive_read_hctx hr) hla
                      have hpchild : PlaceEval (Env.hctx Γ Ω) Ω (pre ++ [PathElem.loan]) child Q
                          .immut out π := by
                        cases hp with
                        | enterReservedLoan he hk hp => cases he; exact hp
                        | base hQ he =>
                            rcases hleaf with ⟨cons, αs_v, τs_v, vs, ηs, ζ, φ, rfl⟩ | ⟨τs_v, vs, V, rfl⟩
                            · cases he
                            · cases he
                        | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he
                        | derefPinnedMutBorrow he
                        | derefShrBorrow he | enterSharedLoan he | enterFakeMutLoan he
                        | enterVirtualMutLoan he
                        | enterVirtualBottom he | cyclicMutLoan he | cyclicResBorrow he
                        | enterDeadMutBorrow he | enterDeadShrBorrow he
                        | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResLoan he
                        | enterActivatedResBorrow he | ifThenElse he => cases he
                      have hread := hr.append (Read.resLoan rfl rfl (.base rfl rfl))
                      obtain ⟨currentOut, rfl, hwriteChild⟩ := hwrite.cons_inv
                      rw [Value.PreparationFuel] at hFuel
                      obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                        shared_access_preparation_fuel_supported hFuel hinv hread hchildView
                          (BC.Ty.WellFormedV.resLoan_iff.mp hw).2.2.2.1
                          hl₀.unfoldStep.2.2.2.1 hl.unfoldStep.2.2.2.1 hσc.2.2.1 hcurrent hacc htgt hT hc hpchild hleaf hwriteChild
                      obtain ⟨xs, hrroot, hvroot, hbelow, htarget, hlife, hfrozen, hi, hbc⟩ :=
                        hprep.lift_pending_current hinv hr hwhole
                          (BC.LftValidV_free.mp hl₀.unfoldStep.1) hr₁ hv₁
                          hb ht hα hβ
                          (hpromise (BC.Ty.WellFormed.resLoan_iff.mp
                            (hsub.wf_fwd hwf.declsWf hwF)).2.2.1)
                          hfuture hv hf
                      exact ⟨Ω₁, _, _, hprep, hrroot, hvroot, hbelow, htarget, hlife, hfrozen,
                        .resLoanCurrent
                          (BC.LftValidV_free.mp hl₀.unfoldStep.1) (BC.LftValid_some.mpr (BC.LftValidV_free.mp hl₀.unfoldStep.2.1)) hctor⟩
                  | cyclicMutLoan he hm hs =>
                      subst v
                      obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                          hborrow, hpchild⟩ := hp.cml_step hleaf
                      rw [Value.PreparationFuel] at hFuel
                      obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                      have hsmall := nextFuel.isLt
                      have hread := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                      have himage := hwfH.toWellFormed.cml_payload_observation hr hborrow hm hs
                      have hvchild := (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hread rfl).trans hwf.declsWf
                        (Env.wellFormed_read_at hwf.bindingsWf hread hwf.declsWf) himage
                      obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                        shared_access_preparation_fuel_supported (hnextFuel hborrow) hinv hread hvchild
                          hw hl₀ hl hσc hsub hwholeAccess htgt hT hc hpchild hleaf hwrite
                      obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                        Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                          himage hl₀ hprep hr₁ hv₁ hctor
                      exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                  | virtualMutLoanSkip he hs | fakeMutLoanSkip he hs
                  | deadMutBorrowEnter he hs | deadShrBorrowEnter he hs
                  | botEnter he hs | shrLoanLeft he hs
                  | activatedResLoanSkip he hs | activatedResBorrowSkip he hs =>
                      obtain ⟨e, child, hdesc⟩ : ∃ e child, v.sharedPreparationChild = some (e, child) := by
                        subst v
                        exact ⟨_, _, rfl⟩
                      have hread := hr.append (Value.sharedPreparationChild_read hdesc)
                      have hpchild := hp.sharedPreparationChild_adt hleaf hdesc
                      have hsize := Value.sharedPreparationChild_size hdesc
                      have hvchild : SharedSubtypeVT D Δ (Env.hctx Γ Ω) child (.resLoan (some a) p initial (some b) f) := by
                        subst v
                        simp only [Value.sharedPreparationChild, Value.preparationChild,
                          Option.some.injEq, Prod.mk.injEq] at hdesc
                        obtain ⟨rfl, rfl⟩ := hdesc
                        exact hs
                      obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                        shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                          hinv hread hvchild hw hl₀ hl hσc hsub hwholeAccess htgt hT hc hpchild
                            hleaf hwrite
                      obtain ⟨root, hrroot, hvroot⟩ :=
                        hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                      exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                  | mutLoan he hβ hm hs | virtualMutLoan he hβ hm hs | cyclicResLoan he hβ hm hs =>
                      subst v
                      have hd := hs.live_reserved_mutLoan_dead hla hwf.declsWf
                      exact ((hd.leDead hβ).not_live (hwf.allLive_read_hctx hr).1).elim
                  | resBorrow he hα hβ hm hf hs =>
                      exact (hs.resBorrow_not_live_resLoan hwf.declsWf hla).elim
                  | activatedResLoan he ht hd hp hc hi | resLoanDeadRight ht hd hp hc hi =>
                      injection ht with h₁
                      rw [BC.LftVar.monadLift_inj] at h₁
                      subst h₁
                      exact (hd.not_live hla).elim
                  | symbolicElim he ht hs | symbolicSubtype he ht hs
                  | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                      cases ht
                  | lit he ht => simp only [reduceCtorEq] at ht
                  | var | tuple | box | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
                  | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
                  | cyclicResBorrow | activatedResBorrow | resBorrowRight
                  | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight
                  | variants | consVariants | variantsAdt | variantsCons =>
                      simp_all only [reduceCtorEq]
                  | folded he hne hfs =>
                      subst he
                      obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
                      obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
                      rcases hfs.live_reserved_source hwf.declsWf hla with
                        ⟨_, _, _, _, _, he'⟩ | ⟨_, _, he'⟩ | ⟨_, _, he'⟩
                      · cases he'
                      · cases he'
                      · cases he'
                  | fnPtr hfe =>
                      subst hfe
                      obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
                      simp_all only [reduceCtorEq]
            · obtain ⟨α, initial, rfl⟩ := hml
              have hd := hsub.live_reserved_mutLoan_dead hlive hwf.declsWf
              have hn : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.mutLoan α initial) initial :=
                .mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl)
              have hvinner := hview.trans hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hn
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                  (BC.Ty.WellFormedV.mutLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc
                  (BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) hsub)
                  hwholeAccess htgt hT hc hp hleaf hwrite
              refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
                .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self (Env.hctx Γ Ω) α)),
                .mutLoan rfl rfl (.refl) hb, .mutLoanDeadLeftOld rfl rfl (by decide) hd ht,
                fun Ξ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Ξ h.unfoldStep.2⟩), ?_, hctor.mutLoan_of_dead hd hl₀⟩
              intro Ξ h
              simp only [BCValueAllFrozenDeep] at h ⊢
              exact ⟨h.1, hf Ξ h.2⟩
            · obtain ⟨α, initial, rfl⟩ := hsl
              have hn : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.shrLoan α initial) initial :=
                .sharedShrLoanLeftOld rfl rfl rfl (.refl)
              have hvinner := hview.trans hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hn
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                  (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc
                  (BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) hsub)
                  hwholeAccess htgt hT hc hp hleaf hwrite
              refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
                BC.SubtypeM.shrLoan_shared hb, .sharedShrLoanLeftOld rfl rfl rfl ht,
                fun Ξ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Ξ h.unfoldStep.2⟩), ?_, .shrLoan hctor⟩
              intro Ξ h
              simp only [BCValueAllFrozenDeep] at h ⊢
              exact ⟨h.1, hf Ξ h.2⟩
    | base hQ hσ hPi =>
        subst Q
        subst σ
        subst Pi
        have hout := BC.Ty.Write.nil_output hwrite
        subst σ'
        exact shared_access_preparation_target_base hinv hr hview hw hl₀ hl hsub htgt hT hc
          hp hleaf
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
            simp only [BC.Ty.shape, reduceCtorEq] at he
        | box inner =>
            have hsinner := hsub.box_inv
            cases hview with
            | box hv ht hchild =>
                subst v
                cases ht
                have hrchild := hr.append (Read.derefBox rfl rfl (.base rfl rfl))
                have hpchild := hp.box_step
                obtain ⟨nextFuel, hnextFuel⟩ :=
                  hpchild.preparationFuel hwf.toWellFormed hleaf
                replace hl₀ := hl₀.unfoldStep
                replace hl := hl.unfoldStep
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported hnextFuel hinv hrchild hchild
                    (BC.Ty.WellFormedV.box_iff.mp hw) hl₀ hl hσc hsinner hacc htgt hT hc hpchild
                      hleaf hwrite₁
                obtain ⟨w', hrroot⟩ := hprep.preparation.read_box hr
                have heq := (hrroot.append (Read.derefBox rfl rfl (.base rfl rfl))).det hr₁
                subst w'
                have hctor' : BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.box inner) (.box η) :=
                  .box hctor
                refine ⟨Ω₁, .box w, .box η, hprep, hrroot, .box rfl rfl hv₁,
                  .box rfl rfl hb, .box rfl rfl ht,
                  fun Γ' h => BC.Ty.ValidLifetimes.ofUnfoldStep (hv Γ' h.unfoldStep), ?_,
                  hctor'⟩
                intro Γ' h
                simp only [BCValueAllFrozenDeep] at h ⊢
                exact hf Γ' h
            | virtualMutLoanSkip hv hs
            | deadMutBorrowEnter hv hs | deadShrBorrowEnter hv hs
            | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
            | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
                obtain ⟨e, child, hdesc⟩ :
                    ∃ e child, v.sharedPreparationChild = some (e, child) := by
                  subst v
                  exact ⟨_, _, rfl⟩
                have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
                have hpchild := hp.sharedPreparationChild hdesc (by simp)
                have hsize := Value.sharedPreparationChild_size hdesc
                have hvchild : SharedSubtypeVT D Δ (Env.hctx Γ Ω) child (.box inner) := by
                  subst v
                  simp only [Value.sharedPreparationChild, Value.preparationChild,
                    Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                    hinv hrchild hvchild hw hl₀ hl hσc hsub
                    (.derefBox rfl rfl rfl hacc) htgt hT hc hpchild hleaf
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs =>
                subst v
                obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                    hborrow, hpchild⟩ := hp.cml_step hleaf
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwfH.toWellFormed.cml_payload_observation hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf)
                  (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hrchild rfl)
                  himage
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hrchild hvchild hw hl₀ hl hσc hsub
                    (.derefBox rfl rfl rfl hacc) htgt hT hc hpchild hleaf
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                    himage hl₀ hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead (Env.hctx Γ Ω) _ :=
                  not_dead_of_live_le
                    (hwf.allLive_read_hctx hr).1 hle
                exact (hn hs.mutLoan_box_inv.1).elim
            | symbolicElim he ht hs | symbolicSubtype he ht hs
            | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                cases ht
            | lit hv ht => simp only [reduceCtorEq] at ht
            | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
            | cyclicResBorrow | activatedResBorrow | activatedResLoan
            | resLoanDeadRight | resBorrowRight
            | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight
            | variants | consVariants | variantsAdt | variantsCons =>
                simp_all only [reduceCtorEq]
            | folded he hne hfs =>
                subst he
                obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
                obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
                exact absurd hfs.toShape (by simp [BC.Ty.shape])
            | fnPtr hfe =>
                subst hfe
                obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
                simp_all only [reduceCtorEq]
            | resBorrow hv hle hge hm hc hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_read_hctx hr).1 hle
                  (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_resBorrow_dead hl₀ hw.closed trivial))).elim
            | resLoan hv hge hle hc hs hm hb =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_read_hctx hr).2.2.1 hle
                  (by simpa only [BC.LftVar.toFree?_monadLift] using (hb.constructor_resLoan_dead rfl hl₀ hw.closed trivial))).elim
            | cyclicResLoan hv hle hm hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_read_hctx hr).1 hle
                  (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_mutLoan_dead rfl hl₀ hw.closed trivial))).elim
        | mutLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨hd, hs⟩ := hsub.mutLoan_box_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.mutLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.derefBox rfl rfl rfl hacc) htgt hT hc hp hleaf (.derefBox rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self (Env.hctx Γ Ω) α)),
              .mutLoan rfl rfl (.refl) hb, .mutLoanDeadLeftOld rfl rfl (by decide) hd ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resBorrow =>
            obtain ⟨inner, he, hn, hs⟩ := hsub.box_source_view hwF
            cases he
        | resLoan α promise current β future =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.2.2.2.1
            obtain ⟨inner, he, hn, hs⟩ := hsub.box_source_view hwF
            have hsmall := BC.Ty.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Ty.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb : BC.Ty.WellFormedV D Δ.toBC _ :=
              (hn.wf_fwd hwf.declsWf hw.toWF).toV
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl hσc
                (.box rfl rfl hs) (.derefBox rfl rfl rfl hacc) htgt hT hc hp hleaf
                (.derefBox rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            have hs := hsub.shrLoan_box_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.derefBox rfl rfl rfl hacc) htgt hT hc hp hleaf (.derefBox rfl rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              BC.SubtypeM.shrLoan_shared hb, .sharedShrLoanLeftOld rfl rfl rfl ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr
        | variants U τs V =>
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
            simp only [BC.Ty.shape, reduceCtorEq] at he
        | mutBorrow α promise inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            have hpwF := (BC.Ty.WellFormed.mutBorrow_iff.mp hwF).2.1
            have hσpw := (BC.Ty.WellFormed.mutBorrow_iff.mp (hsub.wf_fwd hwf.declsWf hwF)).2.1
            obtain ⟨hge, hpromiseInv, hsinner⟩ := hsub.mutBorrow_live_inv
              (BC.LftValidV_free.mp hl.unfoldStep.1)
            cases α with
            | none => exact (hge.not_le_none (BC.LftValidV_free.mp hl.unfoldStep.1)).elim
            | some a =>
                cases hview with
                | mutBorrow hv ht hle hpromise hchild =>
                    subst v
                    simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl, rfl⟩ := ht
                    have hrchild := hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))
                    have hpchild := hp.mutBorrow_step
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed hleaf
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hrchild hchild
                        (BC.Ty.WellFormedV.mutBorrow_iff.mp hw).2.2.1
                        hl₀.unfoldStep.2.2 hl.unfoldStep.2.2 hσc.2.2 hsinner hacc htgt hT hc hpchild
                          hleaf hwrite₁
                    obtain ⟨w', hrroot⟩ := hprep.preparation.read_mutBorrow hr
                    have heq :=
                      (hrroot.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))).det hr₁
                    subst w'
                    have hctor' :
                        BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.mutBorrow (some a) promise inner)
                          (.mutBorrow (some a) promise η) :=
                      .mutBorrow hctor
                    refine ⟨Ω₁, _, .mutBorrow (some a) promise η, hprep, hrroot,
                      .mutBorrow rfl rfl hle hpromise hv₁,
                      .mutBorrow rfl rfl (.refl) (.refl) hb.of_empty_alpha,
                      .mutBorrow rfl rfl hge hpromiseInv ht.of_empty_alpha,
                      fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hv Γ' h.unfoldStep.2.2⟩), ?_, hctor'⟩
                    intro Γ' h
                    simp only [BCValueAllFrozenDeep] at h ⊢
                    exact ⟨h.1, h.2.1, hf Γ' h.2.2⟩
                | pinnedMutBorrow hv ht hle hpromise hchild =>
                    subst v
                    simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl, rfl⟩ := ht
                    have hrchild := hr.append (Read.pinnedMutBorrow rfl rfl (.base rfl rfl))
                    have hpchild := hp.pinnedMutBorrow_step
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed hleaf
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hrchild hchild
                        (BC.Ty.WellFormedV.mutBorrow_iff.mp hw).2.2.1
                        hl₀.unfoldStep.2.2 hl.unfoldStep.2.2 hσc.2.2 hsinner hacc htgt hT hc hpchild hleaf hwrite₁
                    obtain ⟨w', hrroot⟩ := hprep.preparation.read_pinnedMutBorrow hr
                    have heq :=
                      (hrroot.append (Read.pinnedMutBorrow rfl rfl (.base rfl rfl))).det hr₁
                    subst w'
                    have hctor' :
                        BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.mutBorrow (some a) promise inner)
                          (.mutBorrow (some a) promise η) :=
                      .mutBorrow hctor
                    refine ⟨Ω₁, _, .mutBorrow (some a) promise η, hprep, hrroot,
                      .pinnedMutBorrow rfl rfl hle hpromise hv₁,
                      .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl) hb.of_empty_alpha,
                      .mutBorrow rfl rfl hge hpromiseInv ht.of_empty_alpha,
                      fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hv Γ' h.unfoldStep.2.2⟩), ?_, hctor'⟩
                    intro Γ' h
                    simp only [BCValueAllFrozenDeep] at h ⊢
                    exact ⟨h.1, h.2.1, hf Γ' h.2.2⟩
                | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
                | deadMutBorrowEnter hv hs | deadShrBorrowEnter hv hs
                | botEnter hv hs | shrLoanLeft hv hs
                | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
                    obtain ⟨e, child, hdesc⟩ :
                        ∃ e child, v.sharedPreparationChild = some (e, child) := by
                      subst v
                      exact ⟨_, _, rfl⟩
                    have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
                    have hpchild := hp.sharedPreparationChild hdesc (by simp)
                    have hsize := Value.sharedPreparationChild_size hdesc
                    have hvchild :
                        SharedSubtypeVT D Δ (Env.hctx Γ Ω) child (.mutBorrow (some a) promise inner) := by
                      subst v
                      simp only [Value.sharedPreparationChild, Value.preparationChild,
                        Option.some.injEq, Prod.mk.injEq] at hdesc
                      obtain ⟨rfl, rfl⟩ := hdesc
                      exact hs
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                        hinv hrchild hvchild hw hl₀ hl hσc
                        hsub (.derefMutBorrowOld rfl rfl rfl hk hacc) htgt hT hc hpchild hleaf
                        (.mutBorrow (α := some _) rfl rfl rfl hwrite₁)
                    obtain ⟨root, hrroot, hvroot⟩ :=
                      hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                    exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                | cyclicMutLoan hv hm hs =>
                    subst v
                    obtain ⟨π_b, β, storedPromise₀, storedPromise, current₀, current, child,
                        hborrow, hpchild⟩ := hp.cml_step hleaf
                    rw [Value.PreparationFuel] at hFuel
                    obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                    have hsmall := nextFuel.isLt
                    have hrchild := hborrow.append
                      (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                    have himage :=
                      hwfH.toWellFormed.cml_payload_observation hr hborrow hm hs
                    have hvchild := SharedSubtypeVT.trans hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf)
                      (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hrchild rfl) himage
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hnextFuel hborrow)
                        hinv hrchild hvchild hw hl₀ hl hσc hsub
                        (.derefMutBorrowOld rfl rfl rfl hk hacc) htgt hT hc hpchild hleaf
                        (.mutBorrow (α := some _) rfl rfl rfl hwrite₁)
                    obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                      Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                        himage hl₀ hprep hr₁ hv₁ hctor
                    exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                | cyclicMutBorrow hv ht hge hc hs =>
                    subst v
                    exact (hp.not_cyclicMutBorrow_adt hleaf).elim
                | cyclicResBorrow hv ht hborrowLife hm hfutureCompat hs =>
                    subst v
                    simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl, rfl⟩ := ht
                    obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hloan, hpchild⟩ := hp.crb_step
                    obtain ⟨π_l', vis', β_l', f_l', ts_l', current', hloan', htyped, hfuture⟩ :=
                      hwf.toWellFormed.crbToCrlH hr
                    have hpath := hwf.toWellFormed.loanUnique hloan hloan' rfl rfl
                    subst π_l'
                    cases hloan.det hloan'
                    have hrchild := hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
                    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
                    have hwchild := Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf
                    have hbase := BC.SubtypeM.trans
                      ((hlocal.2.2.2.2.1.mem_subtype hm).toSharedRec) hs
                    have hvchild := (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hrchild rfl).trans hwf.declsWf hwchild
                      (BC.SubtypeM.trans (htyped.toSharedRec) hbase)
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed hleaf
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, htarget, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hrchild hvchild
                        (BC.Ty.WellFormedV.mutBorrow_iff.mp hw).2.2.1
                        hl₀.unfoldStep.2.2 hl.unfoldStep.2.2 hσc.2.2 hsinner hacc htgt hT hc hpchild
                          hleaf hwrite₁
                    obtain ⟨Ω₂, base₂, suffix₂, hprep₂, hr₂, hbase₂⟩ :=
                      hprep.finish_reserved_current hinv hr hloan hbase hl₀.unfoldStep.2.2
                        hr₁ hv₁ hctor
                    refine ⟨Ω₂, _, .mutBorrow (some a) promise η, hprep₂, hr₂,
                      .cyclicResBorrow rfl rfl hborrowLife List.mem_cons_self hfutureCompat hbase₂,
                      .mutBorrow rfl rfl (.refl) (.refl) hb.of_empty_alpha,
                      .mutBorrow rfl rfl hge hpromiseInv htarget.of_empty_alpha,
                      fun Ξ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hv Ξ h.unfoldStep.2.2⟩), ?_, .mutBorrow hctor⟩
                    intro Ξ h
                    simp only [BCValueAllFrozenDeep] at h ⊢
                    exact ⟨h.1, h.2.1, hf Ξ h.2.2⟩
                | deadMutBorrow hv ht hge hc hs =>
                    subst v
                    simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl, rfl⟩ := ht
                    have hwv := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
                    have hd := hwv.deadMutBorrow_dead
                    exact ((hd.leDead hge).not_live
                      (BC.LftValidV_free.mp hl₀.unfoldStep.1)).elim
                | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                    subst v
                    have hn : ¬ BC.LftDead (Env.hctx Γ Ω) _ :=
                      not_dead_of_live_le
                        (hwf.allLive_read_hctx hr).1 hle
                    exact (hn (hs.mutLoan_mutBorrow_live_inv
                      (BC.LftValidV_free.mp hl₀.unfoldStep.1)).1).elim
                | symbolicElim he ht hs | symbolicSubtype he ht hs
                | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                    cases ht
                | lit hv ht => simp only [reduceCtorEq] at ht
                | mutBorrowDeadRight ht hd hc =>
                    simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl, rfl⟩ := ht
                    exact (hd.not_live (BC.LftValidV_free.mp hl₀.unfoldStep.1)).elim
                | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan
                | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
                | activatedResBorrow | activatedResLoan | resLoanDeadRight | resBorrowRight
                | shrBorrowDeadRight | variants | consVariants | variantsAdt | variantsCons =>
                  simp_all only [reduceCtorEq]
                | folded he hne hfs =>
                    subst he
                    obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
                    obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
                    exact absurd hfs.toShape (by simp [BC.Ty.shape])
                | fnPtr hfe =>
                    subst hfe
                    obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
                    simp_all only [reduceCtorEq]
                | resBorrow hv hle hge hm hc hs =>
                    subst v
                    exact (not_dead_of_live_le
                      (hwf.allLive_read_hctx hr).1 hle
                      (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_resBorrow_dead hl₀ hw.closed trivial))).elim
                | resLoan hv hge hle hc hs hm hb =>
                    subst v
                    exact (not_dead_of_live_le
                      (hwf.allLive_read_hctx hr).2.2.1 hle
                      (by simpa only [BC.LftVar.toFree?_monadLift] using (hb.constructor_resLoan_dead rfl hl₀ hw.closed trivial))).elim
                | cyclicResLoan hv hle hm hs =>
                    subst v
                    exact (not_dead_of_live_le
                      (hwf.allLive_read_hctx hr).1 hle
                      (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_mutLoan_dead rfl hl₀ hw.closed trivial))).elim
        | mutLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨hd, hs⟩ := hsub.mutLoan_mutBorrow_live_inv
              (BC.LftValidV_free.mp hl.unfoldStep.1)
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.mutLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.derefMutBorrowOld rfl rfl rfl hk hacc) htgt hT hc hp hleaf
                (.mutBorrow (α := some _) rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self (Env.hctx Γ Ω) α)),
              .mutLoan rfl rfl (.refl) hb, .mutLoanDeadLeftOld rfl rfl (by decide) hd ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resLoan α promise current β future =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.2.2.2.1
            obtain ⟨a, p, inner, he, hn, hge, hc', hs⟩ :=
              hsub.mutBorrow_source_view hwF
                (BC.LftValidV_free.mp hl.unfoldStep.1)
            have hsmall := BC.Ty.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Ty.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb : BC.Ty.WellFormedV D Δ.toBC _ :=
              (hn.wf_fwd hwf.declsWf hw.toWF).toV
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl hσc
                (.mutBorrow rfl rfl hge hc'
                      hs.of_empty_alpha)
                (.derefMutBorrowOld rfl rfl rfl hk hacc) htgt hT hc hp hleaf
                (.mutBorrow (α := some _) rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | resBorrow α promise β future =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.2.2.1
            obtain ⟨a, p, inner, he, hn, hge, hc', hs⟩ :=
              hsub.mutBorrow_source_view hwF
                (BC.LftValidV_free.mp hl.unfoldStep.1)
            have hsmall := BC.Ty.accessHead_size_le (.resBorrow α promise β future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Ty.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb : BC.Ty.WellFormedV D Δ.toBC _ :=
              (hn.wf_fwd hwf.declsWf hw.toWF).toV
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl hσc
                (.mutBorrow rfl rfl hge hc'
                      hs.of_empty_alpha)
                (.derefMutBorrowOld rfl rfl rfl hk hacc) htgt hT hc hp hleaf
                (.mutBorrow (α := some _) rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            have hs := hsub.shrLoan_mutBorrow_live_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.derefMutBorrowOld rfl rfl rfl hk hacc) htgt hT hc hp hleaf
                (.mutBorrow (α := some _) rfl rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              BC.SubtypeM.shrLoan_shared hb, .sharedShrLoanLeftOld rfl rfl rfl ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | box inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr
        | variants U τs V =>
            obtain ⟨_, _, _, he, _⟩ := hsub.mutBorrow_source (liveOptV_not_dead hl.unfoldStep.1)
              (by intros; simp) (by intros; simp)
              (by intros; simp) (by intros; simp)
            cases he
    | derefShrBorrow hv hQ hPi hk hacc =>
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
            simp only [BC.Ty.shape, reduceCtorEq] at he
        | shrBorrow α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨hge, hsinner⟩ := hsub.shrBorrow_live_inv
              (BC.LftValidV_free.mp hl.unfoldStep.1)
            cases α with
            | none => exact (hge.not_le_none (BC.LftValidV_free.mp hl.unfoldStep.1)).elim
            | some a =>
                cases hview with
                | @shrBorrow _ _ _ id initialLife initial currentLife storedCurrent
                    targetLife targetInner he ht hle hs =>
                    subst v
                    simp only [BC.Ty.shrBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl⟩ := ht
                    obtain ⟨π_l, vis, β, loan, hloan, hloanLife, hvstored, hpchild⟩ :=
                      hp.shared_link_suffix hwfH.toWellFormed (by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _) hr
                    have hrchild := hloan.append (Read.shrLoan rfl rfl (.base rfl rfl))
                    have hvchild := SharedSubtypeVT.trans hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf) hvstored hs
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed hleaf
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hrchild hvchild
                        (BC.Ty.WellFormedV.shrBorrow_iff.mp hw).1 hl₀.unfoldStep.2 hl.unfoldStep.2 hσc.2
                        hsinner hacc htgt hT hc hpchild hleaf hwrite₁
                    obtain ⟨initial₁, current₁, hrborrow₁, hbelowInitial, hbelowCurrent⟩ :=
                      hprep.preparation.read_sharedBorrow hinv hr
                    have hfinish :
                        ∃ Ω₂ initial₂ current₂, Call.SupportedMatchPreparation D Δ Γ Ω₁ Ω₂ ∧
                          EnvRead Ω₂ pre
                            (.shrBorrow id initialLife initial₂ currentLife current₂) ∧
                          BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) initial₂ η := by
                      by_cases hdone : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) initial₁ η
                      · exact ⟨Ω₁, initial₁, current₁, .refl Ω₁, hrborrow₁, hdone⟩
                      · have hinv₁ := hprep.refinement.preserves hinv
                        have hhid : Ω₁.hidden = Ω.hidden := hprep.refinement.hidden_eq
                        have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
                          simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
                        have hwfH₁ : Env.WellFormedAndLive D Δ (Env.hctx Γ Ω) Ω₁ := by
                          have h := hwf₁.hctx_self
                            (by simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf.not_live)
                          simpa only [hprep.refinement.hctx_eq hwf.declsWf] using h
                        have hwi := (Env.wellFormed_read_at hwf₁.bindingsWf hrborrow₁ hwf₁.declsWf).2.2.1
                        have hli : initial₁.ValidLifetimes (Env.hctx Γ Ω) := by
                          have h := (hwf₁.allLive_read_hctx hrborrow₁).2.1
                          simpa only [hprep.refinement.hctx_eq hwf.declsWf] using h
                        have hwiF : initial₁.WellFormed D Δ.toBC := hwi
                        have hbi := BC.SubtypeM.trans hbelowInitial hs
                        obtain ⟨vis₁, loan₁, hloan₁, -⟩ :=
                          hprep.preparation.shared_prefix (k := .immut) hloan (.base rfl rfl) hr₁
                        cases (hloan₁.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hr₁
                        obtain ⟨π_iH, vis_iH, β_iH, loan_iH, hloan_iH, hle_iH, hview_iH⟩ :=
                          hwf₁.sbToSlH hrborrow₁
                        cases hwf₁.toWellFormed.slUnique hloan₁ hloan_iH
                        cases hloan₁.det hloan_iH
                        simp only [hprep.refinement.hctx_eq hwf₁.declsWf] at hview_iH
                        have hr_m := hloan₁.append (Read.shrLoan rfl rfl (.base rfl rfl))
                        obtain ⟨ζ, hζ, hvζ, hbζ⟩ :=
                          SharedSubtypeVT.source_constructor_pullback hwfH₁
                            (by rw [← hprep.refinement.hctx_eq hwf.declsWf, Env.hctx_idem])
                            hinv₁.borrowDepAcyclic
                            hr_m hli hl₀.unfoldStep.2 hw.1.2 hbi hctor hview_iH hv₁
                        obtain ⟨hlζ, hfζ⟩ := hζ.initial_supportRec hwf₁.declsWf hwiF
                        have hlink :
                            (Value.shrBorrow id initialLife ζ currentLife current₁).SharedBorrowLinked
                              D Δ (Env.hctx Γ Ω₁) Ω₁ := by
                          intro R id' γ₀ initial' γ current' hread
                          obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
                          cases heq
                          exact ⟨π_l, vis₁, β, _, hloan₁, hle_iH,
                            by rw [hprep.refinement.hctx_eq hwf.declsWf]; exact hvζ⟩
                        obtain ⟨Ω₂, hw₂⟩ := hrborrow₁.write_exists
                          (new := .shrBorrow id initialLife ζ currentLife current₁)
                        have hζbelow : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω₁) ζ initial₁ := by
                          rw [hprep.refinement.hctx_eq hwf.declsWf]
                          exact hζ.sharedSubtypeRec hwf₁.declsWf hwiF
                        have href₂ := hw₂.initialRefine hinv₁ hrborrow₁
                          hζbelow hlζ (hfζ _) hlink (hfζ Γ)
                        have hprep₂ : Call.SupportedInitialPreparation D Δ Γ Ω₁ Ω₂ :=
                          ⟨⟨href₂, hw₂.initialViews_at hrborrow₁ hζbelow,
                            hw₂.curFrame_bindings_length⟩,
                            Call.initial_write_support hlζ hfζ hrborrow₁ hw₂⟩
                        exact ⟨Ω₂, ζ, current₁, .initial hprep₂, hw₂.read_written, hbζ⟩
                    obtain ⟨Ω₂, initial₂, current₂, hprep₂, hr₂, hsupport⟩ := hfinish
                    have hctor' :
                        BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.shrBorrow (some a) inner)
                          (.shrBorrow (some a) η) :=
                      .shrBorrow hctor
                    refine ⟨Ω₂, _, .shrBorrow (some a) η, hprep.trans hprep₂, hr₂,
                      .shrBorrow rfl rfl hle hsupport,
                      .shrBorrow rfl rfl (.refl) hb,
                      .shrBorrow rfl rfl hge ht,
                      fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_, hctor'⟩
                    intro Γ' h
                    simp only [BCValueAllFrozenDeep] at h ⊢
                    exact ⟨h.1, hf Γ' h.2⟩
                | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
                | deadMutBorrowEnter hv hs | deadShrBorrowEnter hv hs
                | botEnter hv hs | shrLoanLeft hv hs
                | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
                    obtain ⟨e, child, hdesc⟩ :
                        ∃ e child, v.sharedPreparationChild = some (e, child) := by
                      subst v
                      exact ⟨_, _, rfl⟩
                    have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
                    have hpchild := hp.sharedPreparationChild hdesc (by simp)
                    have hsize := Value.sharedPreparationChild_size hdesc
                    have hvchild : SharedSubtypeVT D Δ (Env.hctx Γ Ω) child (.shrBorrow (some a) inner) := by
                      subst v
                      simp only [Value.sharedPreparationChild, Value.preparationChild,
                        Option.some.injEq, Prod.mk.injEq] at hdesc
                      obtain ⟨rfl, rfl⟩ := hdesc
                      exact hs
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                        hinv hrchild hvchild hw hl₀ hl hσc hsub
                        (.derefShrBorrowOld rfl rfl rfl hk hacc) htgt hT hc hpchild hleaf
                        (.shrBorrow (α := some _) rfl rfl rfl hwrite₁)
                    obtain ⟨root, hrroot, hvroot⟩ :=
                      hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                    exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                | cyclicMutLoan he hm hs =>
                    subst v
                    obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                        hborrow, hpchild⟩ := hp.cml_step hleaf
                    rw [Value.PreparationFuel] at hFuel
                    obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                    have hsmall := nextFuel.isLt
                    have hrchild := hborrow.append
                      (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                    have himage :=
                      hwfH.toWellFormed.cml_payload_observation hr hborrow hm hs
                    have hvchild := SharedSubtypeVT.trans hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf)
                      (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hrchild rfl) himage
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hnextFuel hborrow)
                        hinv hrchild hvchild hw hl₀ hl hσc hsub
                        (.derefShrBorrowOld rfl rfl rfl hk hacc) htgt hT hc hpchild hleaf
                        (.shrBorrow (α := some _) rfl rfl rfl hwrite₁)
                    obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                      Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                        himage hl₀ hprep hr₁ hv₁ hctor
                    exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                | deadShrBorrow hv ht hge hs =>
                    subst v
                    simp only [BC.Ty.shrBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl⟩ := ht
                    have hwv := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
                    have hd := hwv.deadShrBorrow_dead
                    exact ((hd.leDead hge).not_live
                      (BC.LftValidV_free.mp hl₀.unfoldStep.1)).elim
                | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                    subst v
                    have hn : ¬ BC.LftDead (Env.hctx Γ Ω) _ :=
                      not_dead_of_live_le
                        (hwf.allLive_read_hctx hr).1 hle
                    exact (hn (hs.mutLoan_shrBorrow_live_inv
                      (BC.LftValidV_free.mp hl₀.unfoldStep.1)).1).elim
                | symbolicElim he ht hs | symbolicSubtype he ht hs
                | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                    cases ht
                | lit hv ht => simp only [reduceCtorEq] at ht
                | shrBorrowDeadRight ht hd hc =>
                    simp only [BC.Ty.shrBorrow.injEq, BC.LftVar.monadLift_inj] at ht
                    obtain ⟨rfl, rfl⟩ := ht
                    exact (hd.not_live (BC.LftValidV_free.mp hl₀.unfoldStep.1)).elim
                | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow | fakeMutLoan
                | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
                | cyclicResBorrow | activatedResBorrow | activatedResLoan
                | resLoanDeadRight | resBorrowRight | mutBorrowDeadRight
                | variants | consVariants | variantsAdt | variantsCons => simp_all only [reduceCtorEq]
                | folded he hne hfs =>
                    subst he
                    obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
                    obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
                    exact absurd hfs.toShape (by simp [BC.Ty.shape])
                | fnPtr hfe =>
                    subst hfe
                    obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
                    simp_all only [reduceCtorEq]
                | resBorrow hv hle hge hm hc hs =>
                    subst v
                    exact (not_dead_of_live_le
                      (hwf.allLive_read_hctx hr).1 hle
                      (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_resBorrow_dead hl₀ hw.closed trivial))).elim
                | resLoan hv hge hle hc hs hm hb =>
                    subst v
                    exact (not_dead_of_live_le
                      (hwf.allLive_read_hctx hr).2.2.1 hle
                      (by simpa only [BC.LftVar.toFree?_monadLift] using (hb.constructor_resLoan_dead rfl hl₀ hw.closed trivial))).elim
                | cyclicResLoan hv hle hm hs =>
                    subst v
                    exact (not_dead_of_live_le
                      (hwf.allLive_read_hctx hr).1 hle
                      (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_mutLoan_dead rfl hl₀ hw.closed trivial))).elim
        | mutLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨hd, hs⟩ := hsub.mutLoan_shrBorrow_live_inv
              (BC.LftValidV_free.mp hl.unfoldStep.1)
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.mutLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.derefShrBorrowOld rfl rfl rfl hk hacc) htgt hT hc hp hleaf
                (.shrBorrow (α := some _) rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self (Env.hctx Γ Ω) α)),
              .mutLoan rfl rfl (.refl) hb, .mutLoanDeadLeftOld rfl rfl (by decide) hd ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resBorrow =>
            obtain ⟨a, inner, he, hn, hs⟩ := hsub.shrBorrow_source_view hwF
                (BC.LftValidV_free.mp hl.unfoldStep.1)
            cases he
        | resLoan α promise current β future =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.2.2.2.1
            obtain ⟨a, inner, he, hn, hge, hs⟩ := hsub.shrBorrow_source_view hwF
                (BC.LftValidV_free.mp hl.unfoldStep.1)
            have hsmall := BC.Ty.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Ty.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb : BC.Ty.WellFormedV D Δ.toBC _ :=
              (hn.wf_fwd hwf.declsWf hw.toWF).toV
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl hσc
                (.shrBorrow rfl rfl hge hs)
                (.derefShrBorrowOld rfl rfl rfl hk hacc) htgt hT hc hp hleaf
                (.shrBorrow (α := some _) rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            have hs := hsub.shrLoan_shrBorrow_live_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.derefShrBorrowOld rfl rfl rfl hk hacc) htgt hT hc hp hleaf
                (.shrBorrow (α := some _) rfl rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              BC.SubtypeM.shrLoan_shared hb, .sharedShrLoanLeftOld rfl rfl rfl ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | box inner | mutBorrow α promise inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr
        | variants U τs V =>
            obtain ⟨_, _, he, _⟩ := hsub.shrBorrow_source (liveOptV_not_dead hl.unfoldStep.1)
              (by intros; simp) (by intros; simp) (by intros; simp)
            cases he
    | enterMutLoan hv hd hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := BC.Ty.Write.mutLoan_output hwrite
        have hD := hinv.core.wellFormedAndLive.declsWf
        have hsub₁ := BC.SubtypeM.trans hsub
          (BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl))
        obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
          shared_access_preparation_fuel_supported hFuel hinv hr hview hw hl₀ hl.unfoldStep.2 hσc.2
            hsub₁ hacc htgt hT hc hp hleaf hwrite₁
        exact ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb,
          .sharedMutLoanRightOld rfl rfl rfl (ht.mono (BC.Ctx.Le.kill_self _ _)), hv, hf, hctor⟩
    | enterShrLoan hv hk hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := BC.Ty.Write.shrLoan_output hwrite
        have hD := hinv.core.wellFormedAndLive.declsWf
        have hsub₁ := BC.SubtypeM.trans hsub
          (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
        obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
          shared_access_preparation_fuel_supported hFuel hinv hr hview hw hl₀ hl.unfoldStep.2 hσc.2
            hsub₁ hacc htgt hT hc hp hleaf hwrite₁
        exact ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, .shrLoanRightOld rfl rfl ht.of_empty_alpha, hv, hf,
            hctor⟩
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
            simp only [BC.Ty.shape, reduceCtorEq] at he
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
                  hpchild.preparationFuel hwf.toWellFormed hleaf
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported hnextFuel hinv hrchild
                    (hcomponents i hiValue)
                    ((BC.Ty.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
                    (BC.Tys.ValidLifetimes.getElem hl₀.unfoldStep i hiInitial)
                    (BC.Tys.ValidLifetimes.getElem hl.unfoldStep i hiCurrent)
                    (BC.Tys.LCv_iff.mp hσc _ (List.getElem_mem hiCurrent))
                    (hfields i hiInitial) hacc htgt hT hc hpchild hleaf hwrite₁
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_tuple hinv (BC.Ctx.Le.refl _) hr hwhole hiInitial hr₁ hv₁
                have hown :
                    BC.Ty.PlaceProj (Env.hctx Γ Ω) (.tuple initialFields) [.tupleField i] .immut
                      initialFields[i] [.field i] :=
                  .fieldTupleOld rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.baseOld rfl rfl rfl)
                have hownWrite :
                    BC.Ty.Write (.tuple initialFields) [.field i] η (.tuple (initialFields.set i η)) :=
                  .fieldTupleOld rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.emptyOld rfl rfl)
                obtain ⟨hlift, hfreeze⟩ := hown.write_initial_support hownWrite hv hf
                have htarget : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω)
                    (.tuple (initialFields.set i η)) (.tuple (currentFields.set i σ₁)) :=
                  .tuple rfl rfl (by simpa using hlen)
                    (BC.SharedSubtype.set_pair hlen hfields ht)
                have hctor' := hctor.tuple_set hiInitial
                exact ⟨Ω₁, root, _, hprep, hrroot, hvroot, hctor'.sharedSubtypeRec hwf.declsWf hwF,
                  htarget, hlift, hfreeze, hctor'⟩
            | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
            | deadMutBorrowEnter hv hs | deadShrBorrowEnter hv hs
            | botEnter hv hs | shrLoanLeft hv hs
            | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
                obtain ⟨e, child, hdesc⟩ :
                    ∃ e child, v.sharedPreparationChild = some (e, child) := by
                  subst v
                  exact ⟨_, _, rfl⟩
                have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
                have hpchild := hp.sharedPreparationChild hdesc (by simp)
                have hsize := Value.sharedPreparationChild_size hdesc
                have hvchild : SharedSubtypeVT D Δ (Env.hctx Γ Ω) child (.tuple initialFields) := by
                  subst v
                  simp only [Value.sharedPreparationChild, Value.preparationChild,
                    Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                    hinv hrchild hvchild hw hl₀ hl hσc
                    hsub (.fieldTupleOld rfl hget rfl rfl hacc) htgt hT hc hpchild hleaf
                    (.fieldTupleOld rfl hget rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs =>
                subst v
                obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                    hborrow, hpchild⟩ := hp.cml_step hleaf
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwfH.toWellFormed.cml_payload_observation hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf)
                  (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hrchild rfl)
                  himage
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hrchild hvchild hw hl₀ hl hσc hsub
                    (.fieldTupleOld rfl hget rfl rfl hacc) htgt hT hc hpchild hleaf
                    (.fieldTupleOld rfl hget rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                    himage hl₀ hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead (Env.hctx Γ Ω) _ :=
                  not_dead_of_live_le
                    (hwf.allLive_read_hctx hr).1 hle
                exact (hn hs.mutLoan_tuple_inv.1).elim
            | symbolicElim he ht hs | symbolicSubtype he ht hs
            | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                cases ht
            | lit hv ht => simp only [reduceCtorEq] at ht
            | var | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons | bot
            | cyclicResBorrow | activatedResBorrow | activatedResLoan
            | resLoanDeadRight | resBorrowRight
            | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight
            | variants | consVariants | variantsAdt | variantsCons =>
                simp_all only [reduceCtorEq]
            | folded he hne hfs =>
                subst he
                obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
                obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
                exact absurd hfs.toShape (by simp [BC.Ty.shape])
            | fnPtr hfe =>
                subst hfe
                obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
                simp_all only [reduceCtorEq]
            | resBorrow hv hle hge hm hc hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_read_hctx hr).1 hle
                  (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_resBorrow_dead hl₀ hw.closed trivial))).elim
            | resLoan hv hge hle hc hs hm hb =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_read_hctx hr).2.2.1 hle
                  (by simpa only [BC.LftVar.toFree?_monadLift] using (hb.constructor_resLoan_dead rfl hl₀ hw.closed trivial))).elim
            | cyclicResLoan hv hle hm hs =>
                subst v
                exact (not_dead_of_live_le
                  (hwf.allLive_read_hctx hr).1 hle
                  (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_mutLoan_dead rfl hl₀ hw.closed trivial))).elim
        | mutLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨hd, hs⟩ := hsub.mutLoan_tuple_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.mutLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.fieldTupleOld rfl hget rfl rfl hacc) htgt hT hc hp hleaf
                (.fieldTupleOld rfl hget rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self (Env.hctx Γ Ω) α)),
              .mutLoan rfl rfl .refl hb, .mutLoanDeadLeftOld rfl rfl (by decide) hd ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resBorrow =>
            obtain ⟨fields, he, hn, hs⟩ := hsub.tuple_source_view hwF
            cases he
        | resLoan α promise current β future =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.2.2.2.1
            obtain ⟨fields, he, hn, hs⟩ := hsub.tuple_source_view hwF
            have hsmall := BC.Ty.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Ty.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb : BC.Ty.WellFormedV D Δ.toBC _ :=
              (hn.wf_fwd hwf.declsWf hw.toWF).toV
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hn
            have hsub' : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.tuple fields) (.tuple currentFields) :=
              .tuple rfl rfl hs.length_eq
                (fun j hj => hs.get hj (by simpa only [hs.length_eq] using hj))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl hσc
                hsub' (.fieldTupleOld rfl hget rfl rfl hacc) htgt hT hc hp hleaf
                (.fieldTupleOld rfl hget rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            have hs := hsub.shrLoan_tuple_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.fieldTupleOld rfl hget rfl rfl hacc) htgt hT hc hp hleaf
                (.fieldTupleOld rfl hget rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              BC.SubtypeM.shrLoan_shared hb, .sharedShrLoanLeftOld rfl rfl rfl ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | box inner | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner | fnPtr
        | variants U τs V =>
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
        have run {υs initialFields : List BC.Ty}
            (hlenArgs : υs.length = currentτs.length)
            (hhead : ∀ j (hj : j < υs.length), BC.Compat D υs[j] currentτs[j])
            (hlen : initialFields.length = currentFields.length)
            (hfields : ∀ j (hj : j < initialFields.length),
              BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) initialFields[j] currentFields[j])
            (hctorBase : BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ (.cons rootT rootN υs initialFields))
            (hvalid : ∀ Γ', τ₀.ValidLifetimes Γ' →
              (BC.Ty.cons rootT rootN υs initialFields).ValidLifetimes Γ')
            (hfrozen : ∀ Γ', BCValueAllFrozenDeep Γ' τ₀ →
              BCValueAllFrozenDeep Γ' (.cons rootT rootN υs initialFields))
            (hvcons : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.cons rootT rootN υs initialFields)) :
            ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
              SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧ BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧
              BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η
                (.cons rootT rootN currentτs (currentFields.set i σ₁)) ∧
              (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
              (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
              BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η := by
          have hbelow : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω)
              (.cons rootT rootN υs initialFields) τ₀ :=
            hctorBase.sharedSubtypeRec hwf.declsWf hwF
          have hwe := hctorBase.wellFormedV hwf.declsWf hwF
          have hle := hvalid _ hl₀
          have hiInitial : i < initialFields.length := by omega
          have hwhole := hvcons
          cases hvcons with
          | cons hv ht hlenτ hh hlenV hcomponents =>
              subst v
              cases ht
              rename_i flag αv τv values φv
              have hiValue : i < values.length := by omega
              have hrchild := hr.append
                (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))
              have hpchild := hp.adt_step (List.getElem?_eq_getElem hiValue)
              obtain ⟨nextFuel, hnextFuel⟩ :=
                hpchild.preparationFuel hwf.toWellFormed hleaf
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hnextFuel hinv hrchild
                  (hcomponents i hiValue)
                  ((BC.Ty.WellFormedV.cons_iff.mp hwe).2.2 _ (List.getElem_mem hiInitial))
                  (BC.Tys.ValidLifetimes.getElem hle.unfoldStep i hiInitial)
                  (BC.Tys.ValidLifetimes.getElem hl.unfoldStep i hiCurrent)
                  (BC.Tys.LCv_iff.mp hσc _ (List.getElem_mem hiCurrent))
                  (hfields i hiInitial) hacc htgt hT hc hpchild hleaf hwrite₁
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_cons hinv (BC.Ctx.Le.refl _) hr hwhole hiInitial hr₁ hv₁
              exact shared_field_cons_finish hwf.declsWf hwF hlenArgs hhead hlen hfields
                hctorBase hvalid hfrozen hiInitial hprep hrroot hvroot ht hv hf hctor
          | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs
          | deadMutBorrowEnter hv hs | deadShrBorrowEnter hv hs
          | botEnter hv hs | shrLoanLeft hv hs
            | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
              obtain ⟨e, child, hdesc⟩ :
                  ∃ e child, v.sharedPreparationChild = some (e, child) := by
                subst v
                exact ⟨_, _, rfl⟩
              have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
              have hpchild := hp.sharedPreparationChild hdesc (by simp)
              have hsize := Value.sharedPreparationChild_size hdesc
              have hvchild : SharedSubtypeVT D Δ (Env.hctx Γ Ω) child
                  (.cons rootT rootN υs initialFields) := by
                subst v
                simp only [Value.sharedPreparationChild, Value.preparationChild,
                  Option.some.injEq, Prod.mk.injEq] at hdesc
                obtain ⟨rfl, rfl⟩ := hdesc
                exact hs
              have hvold := SharedSubtypeVT.trans hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf) hvchild hbelow
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                  hinv hrchild hvold hw hl₀ hl hσc
                  hsub (.fieldConsOld rfl hget rfl rfl hacc) htgt hT hc hpchild hleaf
                  (.fieldConsOld rfl hget rfl rfl hwrite₁)
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
              exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
          | cyclicMutLoan hv hm hs =>
              subst v
              obtain ⟨π_b, β, promise₀, promise, current₀, current, child,
                  hborrow, hpchild⟩ := hp.cml_step hleaf
              rw [Value.PreparationFuel] at hFuel
              obtain ⟨nextFuel, hnextFuel⟩ := hFuel
              have hsmall := nextFuel.isLt
              have hrchild := hborrow.append
                (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
              have himageCons :=
                hwfH.toWellFormed.cml_payload_observation hr hborrow hm hs
              have himage := BC.SubtypeM.trans himageCons hbelow
              have hvchild := SharedSubtypeVT.trans hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf)
                (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hrchild rfl)
                himage
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported (hnextFuel hborrow)
                  hinv hrchild hvchild hw hl₀ hl hσc hsub
                  (.fieldConsOld rfl hget rfl rfl hacc) htgt hT hc hpchild hleaf
                  (.fieldConsOld rfl hget rfl rfl hwrite₁)
              obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                  himage hl₀ hprep hr₁ hv₁ hctor
              exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
          | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
              subst v
              have hn : ¬ BC.LftDead (Env.hctx Γ Ω) _ :=
                not_dead_of_live_le
                  (hwf.allLive_read_hctx hr).1 hle
              exact (hn hs.mutLoan_cons_inv.1).elim
          | symbolicElim he ht hs | symbolicSubtype he ht hs
          | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
              cases ht
          | lit hv ht => simp only [reduceCtorEq] at ht
          | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow | shrBorrow
          | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
          | cyclicResBorrow | activatedResBorrow | activatedResLoan
          | resLoanDeadRight | resBorrowRight
          | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight
          | variants | consVariants | variantsAdt =>
              simp_all only [reduceCtorEq]
          | folded he hne hfs =>
            subst v
            exact ((Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf).foldedHidden.not_cons
              hne hfs).elim
          | variantsCons hv ht hlenτ hh hlenV hcomponents =>
              subst v
              cases ht
              rename_i τv V values
              have hiValue : i < values.length := by omega
              have hrchild := hr.append
                (Read.fieldVariants rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))
              have hpchild := hp.variants_step (List.getElem?_eq_getElem hiValue)
              obtain ⟨nextFuel, hnextFuel⟩ := hpchild.preparationFuel hwf.toWellFormed hleaf
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hnextFuel hinv hrchild
                  (hcomponents i hiValue)
                  ((BC.Ty.WellFormedV.cons_iff.mp hwe).2.2 _ (List.getElem_mem hiInitial))
                  (BC.Tys.ValidLifetimes.getElem hle.unfoldStep i hiInitial)
                  (BC.Tys.ValidLifetimes.getElem hl.unfoldStep i hiCurrent)
                  (BC.Tys.LCv_iff.mp hσc _ (List.getElem_mem hiCurrent))
                  (hfields i hiInitial) hacc htgt hT hc hpchild hleaf hwrite₁
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_variants hinv (BC.Ctx.Le.refl _) hr hwhole hiInitial hr₁ hv₁
              exact shared_field_cons_finish hwf.declsWf hwF hlenArgs hhead hlen hfields
                hctorBase hvalid hfrozen hiInitial hprep hrroot hvroot ht hv hf hctor
          | fnPtr hfe =>
              subst hfe
              obtain ⟨hP, hv⟩ := PlaceEval.fnPtr_inv hp
              simp_all only [reduceCtorEq]
          | resBorrow hv hle hge hm hc hs =>
              subst v
              exact (not_dead_of_live_le
                (hwf.allLive_read_hctx hr).1 hle
                (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_resBorrow_dead (hvalid _ hl₀) hwe.closed trivial))).elim
          | resLoan hv hge hle hc hs hm hb =>
              subst v
              exact (not_dead_of_live_le
                (hwf.allLive_read_hctx hr).2.2.1 hle
                (by simpa only [BC.LftVar.toFree?_monadLift] using (hb.constructor_resLoan_dead rfl (hvalid _ hl₀) hwe.closed trivial))).elim
          | cyclicResLoan hv hle hm hs =>
              subst v
              exact (not_dead_of_live_le
                (hwf.allLive_read_hctx hr).1 hle
                (by simpa only [BC.LftVar.toFree?_monadLift] using (hs.constructor_mutLoan_dead rfl (hvalid _ hl₀) hwe.closed trivial))).elim
        cases τ₀ with
        | variants T' τs' V' =>
            obtain ⟨fs, rfl, hargs, hfields, hctorBase, hvalid, hfrozen, hvcons⟩ :=
              variants_below_cons_view hwfH (Env.hctx_idem Γ Ω) hinv.borrowDepAcyclic hr hview hw hwF
                hsub
            exact run hargs.length_eq
              (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
              hfields.length_eq
              (fun j hj => hfields.get hj (by simpa only [hfields.length_eq] using hj))
              hctorBase hvalid hfrozen hvcons
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Ty.shape, reduceCtorEq] at he
        | cons U n υs fields =>
            obtain ⟨rfl, rfl, hargs, hfields⟩ := hsub.cons_components hwf.declsWf hwF
            exact run hargs.length_eq
              (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
              hfields.length_eq
              (fun j hj => hfields.get hj (by simpa only [hfields.length_eq] using hj))
              (.refl _) (fun Γ' h => h) (fun Γ' h => h) hview
        | adt U βs υs =>
            obtain ⟨βs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hw.1.1
            obtain ⟨rfl, U_d, hd, hn, rfl, hex₀, hargs, hfields⟩ :=
              hsub.folded_cons_components hwf.declsWf hwF
            have hidx : 0 < U_d.constructors.length := by omega
            obtain ⟨⟨Ud, hUd, hα, hτa⟩, _⟩ := BC.Ty.WellFormedV.adt_iff.mp hw
            cases hUd.unique hd
            have hexpand : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.adt U (βs.map BC.LftVar.ofOpt) υs)
                (.cons U 0 υs (U_d.fieldTypes 0 βs υs)) :=
              .adtStructOld rfl rfl hd (by simpa only [List.length_map] using hα.symm) hn
                rfl
                (fun j hj => .refl) rfl rfl (fun j hj => .refl) (by omega) hex₀
            have hvcons := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hexpand
            obtain ⟨hb, ht, hlift⟩ :=
              BC.SharedSubtype.constructor_common_refinement_of_subtype (.refl)
                (Γ := (Env.hctx Γ Ω)) (c := 0) hwf.declsWf hd hidx hex₀ hwF
            exact run hargs.length_eq
              (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
              hfields.length_eq
              (fun j hj => hfields.get hj (by simpa only [hfields.length_eq] using hj))
              (.legacy (BC.ConstructorRefines.fold hd hidx hex₀) (BC.ResStable.fold hd)) hlift
              (fun Γ' h => h.constructor hwf.declsWf hd hidx hex₀ hw.toL) hvcons
        | mutLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨hd, hs⟩ := hsub.mutLoan_cons_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.mutLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.fieldConsOld rfl hget rfl rfl hacc) htgt hT hc hp hleaf
                (.fieldConsOld rfl hget rfl rfl hwrite₁)
            refine ⟨Ω₁, w, _, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self _ _)),
              .mutLoan rfl rfl .refl hb, .mutLoanDeadLeftOld rfl rfl (by decide) hd ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            have hs : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) inner
                (.cons rootT rootN currentτs currentFields) :=
              BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) hsub
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview
              (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1 hl₀.unfoldStep.2 hl hσc hs
                (.fieldConsOld rfl hget rfl rfl hacc) htgt hT hc hp hleaf
                (.fieldConsOld rfl hget rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D (Env.hctx Γ Ω) (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, _, hprep, hr₁, .shrLoanRight rfl hv₁,
              BC.SubtypeM.shrLoan_shared hb, .sharedShrLoanLeftOld rfl rfl rfl ht,
              fun Γ' h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hv Γ' h.unfoldStep.2⟩), ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resLoan α promise current β future =>
            obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.1
            obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hw.1.2.2.2.1
            have hwparts := BC.Ty.WellFormedV.resLoan_iff.mp hw
            have hd := hsub.constructor_resLoan_dead rfl hl ((hsub.closed_iff hwf.declsWf).mp hw.closed)
              trivial
            have hn : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.resLoan α promise current β future) future :=
              BC.SubtypeM.trans
                (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
                  (.refl) (.refl) (.refl))
                (BC.SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hwparts.1
                  (hwparts.1.symm.trans hwparts.2.1))
                  (.mutLoanDeadLeftOld rfl rfl (by decide)
                    (by simpa only [BC.LftVar.toFree?_monadLift] using hd) (.refl)))
            have hs := hsub.resLoan_cons_future hwf.declsWf hwF
              (hwf.noEmptyView hinv.borrowDepAcyclic hr hview)
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb
                hwparts.2.2.2.2.1 hl₀.unfoldStep.2.2.2.2 hl hσc hs
                (.fieldConsOld rfl hget rfl rfl hacc) htgt hT hc hp hleaf
                (.fieldConsOld rfl hget rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hl₀.unfoldStep.2.2.2.2
              hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | lit | var | mutBorrow | shrBorrow | box | tuple | bot | resBorrow | fnPtr =>
            have hh := sharedAdtHead_back hsub rfl
            cases hh
termination_by (Q.length, fuel, sizeOf τ₀ + sizeOf σ + sizeOf v, reservedInitialRank τ₀)
decreasing_by
  all_goals
    remove_invImage_assumptions
    try clear run
    try clear hco
    try clear hwholeAccess
    try clear hwhole
    try clear hinv
    try clear hr
    try clear hview
    try clear hw
    try clear hl₀
    try clear hl
    try clear hσc
    try clear hsub
    try clear hacc
    try clear htgt
    try clear hT
    try clear hc
    try clear hp
    try clear hleaf
    try clear hwrite
    try clear hwF
    try clear hnoConditional
    try clear hready
    try clear hwf
    try clear hpchild
    try clear hread
    try clear hrchild
    try clear hvchild
    try clear hvold
    try clear himage
    try clear himageCons
    try clear hborrow
    try clear hFuel
    try clear hnextFuel
    try clear hwe
    try clear hle
    try clear hlenArgs
    try clear hhead
    try clear hfields
    try clear hctorBase
    try clear hvalid
    try clear hfrozen
    try clear hvcons
    try clear hbelow
    try clear hcomponents
    try clear hwrite₁
    try clear hvinner
    try clear hviewInner
    try clear hvb
    try clear hn
    try clear hback
    try clear hvf
    try clear hinner
    try clear hs
    try clear hsinner
    try clear hm
    try clear hh
    try clear hla
    try clear hliveσ
    try clear hlive
    try clear hk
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
    {τ₀ σ σ' : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option AdtHeader}
    {τs τs_v : List BC.Ty} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.ValidLifetimes (Env.hctx Γ Ω)) (hl : σ.ValidLifetimes (Env.hctx Γ Ω)) (hσc : σ.LCv [])
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ)
    (hacc : BC.Ty.PlaceProj (Env.hctx Γ Ω) σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v Q .immut (.adt T c cons αs_v τs_v vs ηs ζ φ) π)
    (hwrite : BC.Ty.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η,
      MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η σ' ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η := by
  obtain ⟨Ω₁, w, η, hprep, hr₁, hrest⟩ :=
    shared_access_preparation_fuel_supported hFuel
      hinv hr hview hw hl₀ hl hσc hsub hacc (Or.inl ⟨_, _, rfl, rfl, hex⟩) hT hc hp
      (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩) hwrite
  exact ⟨Ω₁, w, η, hprep.preparation, hr₁, hrest⟩

/-- `shared_access_preparation_supported` for any match-preparation leaf (an ADT value or
    a set of variants with the selected constructor) and any match target. -/
theorem shared_access_preparation_supported_target
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty} {out : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.ValidLifetimes (Env.hctx Γ Ω)) (hl : σ.ValidLifetimes (Env.hctx Γ Ω))
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ)
    (hacc : BC.Ty.PlaceProj (Env.hctx Γ Ω) σ Q .immut τ_p Pi) (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v Q .immut out π) (hleaf : out.ConsLeaf T c)
    (hwrite : BC.Ty.Write σ Pi τ_n σ') :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧ BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η σ' ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed hleaf
  exact shared_access_preparation_fuel_supported hFuel
    hinv hr hview hw hl₀ hl
    (BC.Ty.ClosedIn.toLCv ((hsub.closed_iff hwf.declsWf).mp hw.closed)) hsub hacc htgt hT hc hp
    hleaf hwrite

/-- `shared_access_preparation_supported_target` at a folded ADT. -/
theorem shared_access_preparation_supported_leaf
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {out : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.ValidLifetimes (Env.hctx Γ Ω)) (hl : σ.ValidLifetimes (Env.hctx Γ Ω))
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ)
    (hacc : BC.Ty.PlaceProj (Env.hctx Γ Ω) σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v Q .immut out π) (hleaf : out.ConsLeaf T c)
    (hwrite : BC.Ty.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧ BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η σ' ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η :=
  shared_access_preparation_supported_target hinv hr hview hw hl₀ hl hsub hacc
    (Or.inl ⟨_, _, rfl, rfl, hex⟩) hT hc hp hleaf hwrite

theorem shared_access_preparation_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option AdtHeader}
    {τs τs_v : List BC.Ty} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.ValidLifetimes (Env.hctx Γ Ω)) (hl : σ.ValidLifetimes (Env.hctx Γ Ω))
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ)
    (hacc : BC.Ty.PlaceProj (Env.hctx Γ Ω) σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v Q .immut (.adt T c cons αs_v τs_v vs ηs ζ φ) π)
    (hwrite : BC.Ty.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧ BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η σ' ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η :=
  shared_access_preparation_supported_leaf hinv hr hview hw hl₀ hl hsub hacc hT hc hex hp
    (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩) hwrite

theorem shared_access_preparation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option AdtHeader}
    {τs τs_v : List BC.Ty} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ₀)
    (hw : τ₀.WellFormedV D Δ.toBC)
    (hl₀ : τ₀.ValidLifetimes (Env.hctx Γ Ω)) (hl : σ.ValidLifetimes (Env.hctx Γ Ω))
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ)
    (hacc : BC.Ty.PlaceProj (Env.hctx Γ Ω) σ Q .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v Q .immut (.adt T c cons αs_v τs_v vs ηs ζ φ) π)
    (hwrite : BC.Ty.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ ∧ BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η σ' ∧
      (∀ Γ', τ₀.ValidLifetimes Γ' → η.ValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed (Or.inl ⟨ _, _, _, _, _, _, _, rfl⟩)
  exact shared_access_preparation_fuel hFuel
    hinv hr hview hw hl₀ hl
    (BC.Ty.ClosedIn.toLCv ((hsub.closed_iff hwf.declsWf).mp hw.closed)) hsub hacc hT hc hex hp
    hwrite

end BorrowCheck.LLBCA

end
