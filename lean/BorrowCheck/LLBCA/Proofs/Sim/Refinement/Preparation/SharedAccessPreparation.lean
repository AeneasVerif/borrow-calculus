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

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem BC.Write.nil_output
    {σ new out : BC.Value} (h : BC.Write σ [] new out) : out = new :=
  h.nil_inv

private theorem BC.SharedSubtype.adt_name
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T U : String}
    {αs βs : List (Option Lifetime)} {τs σs : List BC.Value}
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

private theorem rss_constructor_resBorrow_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p f target : BC.Value}
    (h : ResolvedSharedSubtype D Δ.toBC Γ S (.resBorrow α p β f) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ObservationHead) :
    BC.LftDead Γ α := by
  have hh' : (S.resolve target).ObservationHead := by
    cases target with
    | box _ | tuple _ | adt _ _ _ | cons _ _ _ _ =>
        simp only [SymbolFacts.resolve, BC.Value.ObservationHead]
    | mutBorrow β _ _ | shrBorrow β _ =>
        cases β with
        | none => simp only [BC.Value.ObservationHead] at hh
        | some _ => simp only [SymbolFacts.resolve, BC.Value.ObservationHead]
    | _ => simp only [BC.Value.ObservationHead] at hh
  simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at h
  exact h.constructor_resBorrow_dead (S.allValidLifetimes_resolve hl) hh'

private theorem rss_constructor_resLoan_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c f target : BC.Value}
    (h : ResolvedSharedSubtype D Δ.toBC Γ S (.resLoan α p c β f) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    BC.LftDead Γ β := by
  simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at h
  exact h.constructor_resLoan_dead rfl (S.allValidLifetimes_resolve hl)
    (BC.Value.ConstructorHead.resolve S _ hh)

private theorem rss_constructor_mutLoan_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {inner target : BC.Value}
    (h : ResolvedSharedSubtype D Δ.toBC Γ S (.mutLoan α inner) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    BC.LftDead Γ α := by
  simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at h
  exact h.constructor_mutLoan_dead rfl (S.allValidLifetimes_resolve hl)
    (BC.Value.ConstructorHead.resolve S _ hh)


private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.box τ)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.box τ) := by
  exact ⟨h.mutLoan_dead_of_fields (kind := 0) rfl,
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_box_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Value}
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
  | derefShrBorrow hv hl hQ hk hp | enterDeadMutBorrow hv hk hp
  | enterDeadShrBorrow hv hk hp | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterActivatedResBorrow hv hp | cyclicResBorrow hv hl hQ hk hp
  | enterReservedLoan hv hk hp | enterActivatedResLoan hv hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | ifThenElse hv hp => cases hv

private theorem PlaceEval.not_conditional_adt
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {Q : Projs}
    {s : SymbolId} {b : Bool} {child : Value} {other : BC.Value}
    {T : String} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : PlaceEval Γ Ω pre (.ifThenElse s b child other) Q .immut
      (.adt T c cons αs τs vs) π) : False := by
  cases h with
  | ifThenElse he hp =>
      /- PlaceEval now traverses the actual conditional payload. The child
      derivation reaching an ADT does not supply the contradiction required
      by this legacy exclusion helper. No premise excludes such traversal;
      its callers need a conditional preparation argument instead. -/
      sorry
  | base hQ he => cases he
  | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he
  | derefShrBorrow he | enterDeadMutBorrow he | enterDeadShrBorrow he
  | enterSharedLoan he | enterVirtualMutLoan he | enterFakeMutLoan he
  | cyclicMutLoan he | enterActivatedResBorrow he | cyclicResBorrow he
  | enterReservedLoan he | enterActivatedResLoan he | enterVirtualBottom he
  | fieldTuple he | fieldAdt he => cases he

/- This proof observer recognizes a conditional root through shared loans and
   dead mutable/future-loan views. It does not inspect either conditional branch
   and does not assert that a conditional has a source-place projection. -/
private def conditionalInitialHead (Γ : BC.LftCtx) : BC.Value → Prop
  | .ifThenElse .. => True
  | .mutLoan α inner => BC.LftDead Γ α ∧ conditionalInitialHead Γ inner
  | .shrLoan _ inner => conditionalInitialHead Γ inner
  | .resLoan _ _ _ β future => BC.LftDead Γ β ∧ conditionalInitialHead Γ future
  | _ => False

private theorem conditionalInitialHead_back
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    conditionalInitialHead Γ w → conditionalInitialHead Γ v := by
  apply BC.SharedSubtype.rec (t := h)
    (motive_1 := fun Γ v w _ => conditionalInitialHead Γ w → conditionalInitialHead Γ v)
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
    intro Γ v w he hh
    simpa only [he] using hh
  case transRule =>
    intro Γ v u w h₀ h₁ ih₀ ih₁ hh
    exact ih₀ (ih₁ hh)
  case resLoan =>
    intro Γ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf hh
    subst v; subst w
    exact ⟨hh.1.leDead hb, ihf hh.2⟩
  case resLoanActivate | resLoanDeadRight =>
    intros
    subst_vars
    assumption
  case resBorrow | resBorrowActivate | resBorrowDeadRight
  | mutBorrow | shrBorrow | box | tuple | bot | mutBorrowDeadRight
  | shrBorrowDeadRight | adt | cons | consAdt | adtStruct
  | literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    contradiction
  case mutLoan =>
    intro Γ v w α β a b he₀ he₁ hl hs ih hh
    subst v; subst w
    exact ⟨hh.1.leDead hl, ih hh.2⟩
  case shrLoan =>
    intro Γ v w α β a b he₀ he₁ hs ih hh
    subst v; subst w
    exact ih hh
  case mutLoanDeadLeft =>
    intro Γ v w α a b he₀ he₁ hd hs ih hh
    subst v; subst w
    exact ⟨hd, ih hh⟩
  case shrLoanLeft =>
    intro Γ v w α a b he₀ he₁ hs ih hh
    subst v; subst w
    exact ih hh
  case mutLoanRight =>
    intro Γ v w α a b he₀ he₁ hs ih hh
    subst v; subst w
    have he := BC.LftCtx.kill_eq_of_dead hh.1
    have hb := ih (by simpa only [he] using hh.2)
    simpa only [he] using hb
  case shrLoanRight =>
    intro Γ v w α a b he₀ he₁ hs ih hh
    subst v; subst w
    exact ih hh
  case ifThenElse =>
    intro Γ v w a b a' b' s he₀ he₁ ha hb iha ihb hh
    subst v
    trivial
  case ifThenElseElim =>
    intro Γ v w a b s he ha hb iha ihb hh
    subst v
    trivial
  case covariant | contravariant | invariant =>
    intros
    trivial

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutBorrow_live_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {β : Lifetime} {promise promise' σ τ : BC.Value}
    (hD : D.WellFormed) (hw : (BC.Value.mutBorrow α promise σ).WellFormed D Δ)
    (hl : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α promise σ) (.mutBorrow (some β) promise' τ)) :
    BC.LftGe Γ α (some β) ∧ BC.Compat D promise promise' ∧
      BC.SharedSubtype D Δ Γ σ τ := by
  obtain ⟨a, p, inner, he, hg, hc, hs⟩ :=
    h.mutBorrow_source hD hw hl (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp)
  cases he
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
    (by simp only [BC.accessFields, ↓reduceIte, if_neg hd]),
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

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
  obtain ⟨a, inner, he, hg, hs⟩ := h.shrBorrow_source hl
    (by intros; simp) (by intros; simp) (by intros; simp)
  cases he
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
    (by simp only [BC.accessFields, ↓reduceIte, if_neg hd]),
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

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
    .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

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
  exact ⟨h.mutLoan_cons_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

/-- Make the actual stored initial annotation admit the program projections.
    This is one checked initial step, not an assumed projection through the
    original annotation. The source link, frozen support, and enclosing
    binding checks are derived; the current annotation and BC image stay fixed. -/
theorem EnvRead.prepare_initial_access
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_b : Path} {ℓ : LoanId} {P_b Q : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {τ₀ σ : BC.Value} {Pi : BC.PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω π_b (.shrBorrow ℓ P_b α₀ τ₀ α σ))
    (ha : BC.Access Γ σ Q .immut (.adt T αs τs) Pi) :
    ∃ Ω₁ expanded leaf Pi₀,
      InitialPreparation D Δ Γ S Ω Ω₁ ∧
      EnvRead Ω₁ π_b (.shrBorrow ℓ P_b α₀ expanded α σ) ∧
      BC.SharedSubtype D Δ.toBC Γ expanded τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ expanded ∧
      BC.Access Γ expanded Q .immut leaf Pi₀ ∧
      BC.SharedSubtype D Δ.toBC Γ leaf (.adt T αs τs) ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → expanded.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' expanded) ∧
      BC.WriteRelated D Δ.toBC Γ expanded Pi₀ σ Pi ∧
      Env.SimInvariant D Δ Γ S [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨π_l, π_p, vis, β, v_l, v_p, hloan, hle, hp, hv⟩ := hwf.sbToSl hr
  obtain ⟨ρ_p, hr_p⟩ :=
    hp.envRead_output (hloan.append (Read.shrLoan rfl rfl (.base rfl rfl)))
  have hco : BC.AccessCoherent D Δ.toBC Γ τ₀ :=
    hwf.accessCoherent hinv.borrowDepAcyclic hr_p hv
  have hall := hwf.allLive_of_envRead hr
  -- S-migration blocker: `Value.WellFormed` of a shared borrow now retains only the
  -- resolved bound `ResolvedSharedSubtype … S τ₀ σ` (approved ValueWF change); the raw
  -- `BC.SharedSubtype τ₀ σ` consumed by `SharedSubtype.initial_access` is not derivable
  -- from the invariant when `τ₀` contains a guard-known `ifThenElse`.  This auxiliary
  -- has no callers; restating it over `S.resolve τ₀` (or retiring it) is an owner decision.
  have hraw : BC.SharedSubtype D Δ.toBC Γ τ₀ σ := sorry
  obtain ⟨expanded, leaf, Pi₀, hb, he, ha₀, hs, hl, hf, hwriteRel⟩ :=
    hraw.initial_access hwf.declsWf hw.2.2.1 hall.2.1 hco hall.2.2.2 ha
  have hv' := SharedSubtypeVT.trans hwf.declsWf
    (Env.wellFormed_read_at hwf.bindingsWf hr_p) hv he
  have hlink : (Value.shrBorrow ℓ P_b α₀ expanded α σ).SharedBorrowLinked D Δ Γ S Ω := by
    intro R id P γ₀ initial γ current hread
    obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
    cases heq
    exact ⟨π_l, π_p, vis, β, v_l, v_p, hloan, hle, hp, hv'⟩
  obtain ⟨Ω₁, hwrite⟩ := hr.write_exists
    (new := .shrBorrow ℓ P_b α₀ expanded α σ)
  have href := hwrite.initialRefine hinv hr hb hl (hf Γ) hlink
  have hprep : InitialPreparation D Δ Γ S Ω Ω₁ :=
    ⟨href, hwrite.initialViews_at hr
      (ResolvedSharedSubtype.of_sharedSubtype_target hwf.declsWf hb hw.2.2.1), hwrite.curFrame_bindings_length⟩
  have hr₁ : EnvRead Ω₁ π_b (.shrBorrow ℓ P_b α₀ expanded α σ) := by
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

private theorem conditional_initial_not_adt_place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {s : SymbolId} {left right : BC.Value}
    {T : String} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ S v (.ifThenElse s left right))
    (hunknown : S.guard s = none)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs τs vs) π) : False := by
  have hhead : conditionalInitialHead Γ (S.resolve (.ifThenElse s left right)) := by
    simp only [SymbolFacts.resolve, hunknown, conditionalInitialHead]
  cases hview with
  | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs
  | ifThenElseElim he hs ho | ifThenElseKnownElim he ht hs =>
      subst v
      exact hp.not_conditional_adt
  | ifThenElseKnownIntroTrue ht hg | ifThenElseKnownIntroFalse ht hg =>
      cases ht
      rw [hunknown] at hg
      cases hg
  | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
      subst v
      have hh := conditionalInitialHead_back hs hhead
      simp only [SymbolFacts.resolve, conditionalInitialHead] at hh
      exact (hh.1.leDead hle).not_live (hwf.allLive_of_envRead hr).1
  | resLoan he hge hle hc hs hm hb =>
      subst v
      have hh := conditionalInitialHead_back hb hhead
      simp only [SymbolFacts.resolve, conditionalInitialHead] at hh
      exact (hh.1.leDead hle).not_live (hwf.allLive_of_envRead hr).2.2.1
  | resBorrow he hα hβ hm hf hs =>
      have hh := conditionalInitialHead_back hs hhead
      simp only [SymbolFacts.resolve, conditionalInitialHead] at hh
  | cyclicMutLoan he hm hs hwt =>
      subst v
      obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
      rw [Value.PreparationFuel] at hFuel
      obtain ⟨nextFuel, hnextFuel⟩ := hFuel
      have hsmall := nextFuel.isLt
      have hread := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have himage := hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
      have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
        (Env.wellFormed_read_at hwf.bindingsWf hread) (hwf.guardsKnown hread)
        (hwf.sharedSubtype_refl hread rfl) himage hwt
      exact conditional_initial_not_adt_place (hnextFuel hborrow) hwf hread hvchild hunknown
        hpchild
  | deadMutBorrowSkip he hs | deadShrBorrowSkip he hs
  | virtualMutLoanSkip he hs | fakeMutLoanSkip he hs | botEnter he hs | shrLoanLeft he hs
  | activatedResLoanSkip he hs | activatedResBorrowSkip he hs =>
      obtain ⟨e, child, hdesc⟩ : ∃ e child, v.sharedPreparationChild = some (e, child) := by
        subst v
        exact ⟨_, _, rfl⟩
      have hread := hr.append (Value.sharedPreparationChild_read hdesc)
      have hpchild := hp.sharedPreparationChild_adt hdesc
      have hsize := Value.sharedPreparationChild_size hdesc
      have hvchild : SharedSubtypeVT D Δ Γ S child (.ifThenElse s left right) := by
        subst v
        simp only [Value.sharedPreparationChild, Value.preparationChild,
          Option.some.injEq, Prod.mk.injEq] at hdesc
        obtain ⟨rfl, rfl⟩ := hdesc
        exact hs
      exact conditional_initial_not_adt_place (hFuel.sharedChild hdesc) hwf hread hvchild hunknown
        hpchild
  | lit he ht | var he ht | tuple he ht | box he ht | mutBorrow he ht
  | cyclicMutBorrow he ht | deadMutBorrow he ht | shrBorrow he ht | deadShrBorrow he ht
  | fakeMutLoan he ht | shrLoan he ht | botBot he ht | adt he ht | cons he ht
  | cyclicResBorrow he ht | activatedResBorrow he ht | activatedResLoan he ht
  | symbolicElim he ht | symbolicSubtype he ht =>
      cases ht
  | bot ht | resLoanDeadRight ht | resBorrowDeadRight ht | mutLoanRight ht
  | shrLoanRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht =>
      cases ht
termination_by (fuel, sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_all only [Value.sharedPreparationChild, Value.preparationChild,
      Option.some.injEq, Prod.mk.injEq]
    first
    | exact Prod.Lex.left _ _ hsmall
    | exact Prod.Lex.right _ hsize

private theorem Call.SupportedMatchPreparation.initial_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {pre : Path} {v w : Value} {initial base refined target : BC.Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ S Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ Γ S v initial)
    (hw : initial.WellFormed D Δ.toBC) (hl : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hb : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base refined)
    (hr₁ : EnvRead Ω₁ pre w) (hnew : SharedSubtypeVT D Δ Γ S w refined)
    (ht : BC.SharedSubtype D Δ.toBC Γ refined target) :
    ∃ η, SharedSubtypeVT D Δ Γ S w η ∧
      BC.SharedSubtype D Δ.toBC Γ η initial ∧ BC.SharedSubtype D Δ.toBC Γ η target ∧
      (∀ Γ', initial.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' initial → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ initial η :=
  hprep.source_initial_pullback hinv hr hold hw hl hlb hb hctor hr₁ hnew ht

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
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ S v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η,
      Call.SupportedMatchPreparation D Δ Γ S Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ S w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hnoConditional : ∀ s left right, τ₀ ≠ .ifThenElse s left right := by
    intro s left right he
    subst τ₀
    have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    cases hg : S.guard s with
    | none => exact conditional_initial_not_adt_place hFuel hwf hr hview hg hp
    | some b =>
        -- S-migration hole H-SAP-C: with a known guard the conditional initial view
        -- `.ifThenElse s left right` is a genuine S-case (e.g. `ifThenElseKnownIntro*` with an
        -- ADT source whose place evaluation yields the ADT). Excluding it is no longer
        -- possible; the selected-constructor preparation must instead resolve the guard and
        -- prepare through the selected branch. That branch-resolution preparation is not yet
        -- built. Plan: VT `v left` via `trans_resolved`; recurse on `left` (measure decreases);
        -- output `η' = .ifThenElse s η right` via `ifThenElseKnownIntro*`. Missing pieces:
        -- (a) raw inversion `.ifThenElse s left right ⊑ σ ⇒ left ⊑ σ` through wrappers;
        -- (b) the raw output `η' ⊑ σ'` is unobtainable (it needs `right ⊑ σ'`, and `right`
        --     may carry a different constructor), so this auxiliary's output must become
        --     `ResolvedSharedSubtype η σ'` (sole consumer RefinePlace.lean:69 can adapt via
        --     `trans_resolved`);
        -- (c) a proof-local `SourceConstructorRefines` case for a guard-selected branch.
        -- Same conditional-source family as baseline owner-gated TODOs
        -- ConstructorObservation:914, ConstructorInitial:884, AccessPullback:100, SAP:136.
        sorry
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
            have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hwholeAccess : BC.Access Γ (.resLoan (some aσ) pσ cσ bσ fσ) Q .immut
                (.adt T αs τs) (.loan :: Pi) :=
              .enterReservedLoan rfl hlive hk rfl rfl hacc
            have hco : BC.AccessCoherent D Δ.toBC Γ τ₀ :=
              hwf.accessCoherent hinv.borrowDepAcyclic hr hview
            rcases hsub.live_reserved_source hlive with hrl | hml | hsl
            · obtain ⟨a, p, initial, b, f, rfl⟩ := hrl
              cases b with
              | none =>
                  obtain rfl := hco.resLoan_empty_observer hl₀
                  have hh := BC.Value.WellFormed.resLoan_iff.mp hw
                  have hn : BC.SharedSubtype D Δ.toBC Γ (.resLoan none p initial none f) f :=
                    (BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw
                  have hback : BC.SharedSubtype D Δ.toBC Γ f (.resLoan none p initial none f) :=
                    .transRule (.mutLoanRight rfl rfl (.refl rfl))
                      (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
                  have hvf := hview.trans hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr) hn
                  obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                    shared_access_preparation_fuel_supported hFuel hinv hr hvf hh.2.2.2.2
                      hl₀.2.2.2.2 hl (.transRule hback hsub) hwholeAccess hT hc hp hwrite
                  obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀
                    hl₀.2.2.2.2 hn hctor hr₁ hv₁ ht
                  exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
              | some b =>
                  have hbn : ¬ BC.LftDead Γ (some b) := fun hd => hd.not_live hl₀.2.1
                  obtain ⟨hα, hβ, hpromise, hcurrent, hfuture⟩ := hsub.live_reserved_current hlive hbn
                  cases a with
                  | none => exact ((BC.LftDead.empty.leDead hα).not_live hlive).elim
                  | some a =>
                      have hwhole := hview
                      cases hview with
                      | resLoan he ha hb hp₀ hvchild hm hbase hwt =>
                          subst v
                          rename_i child storedPromise promiseView currentView storedFuture futureView
                            suffix res vis ℓ a₀ b₀ α αView β βView
                          obtain ⟨view, promise₀, hmem, ha₀, hb₀, hp₁, hpr₁, hchildView, hf₁⟩ :=
                            hwhole.pending_current hwf.declsWf
                              (Env.wellFormed_read_at hwf.bindingsWf hr)
                              (hwf.allLive_of_envRead hr) hl₀.1
                              (hwf.guardsKnown (hr.append (Read.resLoan rfl rfl (.base rfl rfl))))
                          have hpchild : PlaceEval Γ Ω (pre ++ [PathElem.loan]) child Q .immut
                              (.adt T c cons αs_v τs_v vs) π := by
                            cases hp with
                            | enterReservedLoan he hk hp => cases he; exact hp
                            | base hQ he => cases he
                            | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he
                            | derefShrBorrow he | enterSharedLoan he | enterFakeMutLoan he
                            | enterVirtualMutLoan he | enterDeadMutBorrow he | enterDeadShrBorrow he
                            | enterVirtualBottom he | cyclicMutLoan he | cyclicResBorrow he
                            | fieldTuple he | fieldAdt he | enterActivatedResLoan he
                            | enterActivatedResBorrow he | ifThenElse he => cases he
                          have hread := hr.append (Read.resLoan rfl rfl (.base rfl rfl))
                          obtain ⟨currentOut, rfl, hwriteChild⟩ := hwrite.cons_inv
                          rw [Value.PreparationFuel] at hFuel
                          obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                            shared_access_preparation_fuel_supported hFuel hinv hread hchildView
                              (BC.Value.WellFormed.resLoan_iff.mp hw).2.2.2.1
                              hl₀.2.2.2.1 hl.2.2.2.1 hcurrent hacc hT hc hpchild hwriteChild
                          obtain ⟨hrroot, hvroot, hbelow, htarget, hlife, hfrozen, hi, hbc⟩ :=
                            hprep.lift_pending_current hinv hr hwhole hl₀.1 hr₁ hv₁
                              hb ht hα hβ hpromise hfuture hv hf
                          exact ⟨Ω₁, _, _, hprep, hrroot, hvroot, hbelow, htarget, hlife, hfrozen,
                            .resLoanCurrent hl₀.1 hl₀.2.1 hctor⟩
                      | cyclicMutLoan he hm hs hwt =>
                          subst v
                          obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
                          rw [Value.PreparationFuel] at hFuel
                          obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                          have hsmall := nextFuel.isLt
                          have hread := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                          have himage := hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                          have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                            (Env.wellFormed_read_at hwf.bindingsWf hread) (hwf.guardsKnown hread)
                            (hwf.sharedSubtype_refl hread rfl) himage hwt
                          obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                            shared_access_preparation_fuel_supported (hnextFuel hborrow) hinv hread hvchild
                              hw hl₀ hl hsub hwholeAccess hT hc hpchild hwrite
                          obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                            Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                              himage hl₀ hprep hr₁ hv₁ hctor
                          exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                      | deadMutBorrowSkip he hs | deadShrBorrowSkip he hs
                      | virtualMutLoanSkip he hs | fakeMutLoanSkip he hs
                      | botEnter he hs | shrLoanLeft he hs
                      | activatedResLoanSkip he hs | activatedResBorrowSkip he hs =>
                          obtain ⟨e, child, hdesc⟩ : ∃ e child, v.sharedPreparationChild = some (e, child) := by
                            subst v
                            exact ⟨_, _, rfl⟩
                          have hread := hr.append (Value.sharedPreparationChild_read hdesc)
                          have hpchild := hp.sharedPreparationChild_adt hdesc
                          have hsize := Value.sharedPreparationChild_size hdesc
                          have hvchild : SharedSubtypeVT D Δ Γ S child (.resLoan (some a) p initial (some b) f) := by
                            subst v
                            simp only [Value.sharedPreparationChild, Value.preparationChild,
                              Option.some.injEq, Prod.mk.injEq] at hdesc
                            obtain ⟨rfl, rfl⟩ := hdesc
                            exact hs
                          obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                            shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                              hinv hread hvchild hw hl₀ hl hsub hwholeAccess hT hc hpchild hwrite
                          obtain ⟨root, hrroot, hvroot⟩ :=
                            hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                          exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                      | mutLoan he hβ hm hs | virtualMutLoan he hβ hm hs | cyclicResLoan he hβ hm hs =>
                          subst v
                          simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                          have hd := hs.live_reserved_mutLoan_dead hl₀.1
                          exact ((hd.leDead hβ).not_live (hwf.allLive_of_envRead hr).1).elim
                      | resBorrow he hα hβ hm hf hs =>
                          simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                          exact (hs.resBorrow_not_live_resLoan hl₀.1).elim
                      | activatedResLoan he ht hd hp hc hi | resLoanDeadRight ht hd hp hc hi =>
                          cases ht
                          exact (hd.not_live hl₀.1).elim
                      | ifThenElseElim he hchild hother =>
                          subst v
                          exact hp.not_conditional_adt.elim
                      | ifThenElseKnownElim he hg hs =>
                          subst v
                          exact hp.not_conditional_adt.elim
                      | ifThenElseKnownIntroTrue ht hg hs hcompat hwt
                      | ifThenElseKnownIntroFalse ht hg hs hcompat hwt =>
                          cases ht
                      | symbolicElim he ht hs | symbolicSubtype he ht hs
                      | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                          cases ht
                      | lit he ht => simp only [reduceCtorEq] at ht
                      | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow
                      | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
                      | cyclicResBorrow | activatedResBorrow | resBorrowDeadRight
                      | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
                          simp_all only [reduceCtorEq]
            · obtain ⟨α, initial, rfl⟩ := hml
              have hd := hsub.live_reserved_mutLoan_dead hlive
              have hn : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α initial) initial :=
                .mutLoanDeadLeft rfl rfl hd (.refl rfl)
              have hvinner := hview.trans hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr) hn
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                  (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl
                  (.transRule (.mutLoanRight rfl rfl (.refl rfl)) hsub)
                  hwholeAccess hT hc hp hwrite
              refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
                .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
                .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
                fun Ξ h => ⟨h.1, hv Ξ h.2⟩, ?_, hctor.mutLoan_of_dead hd hl₀⟩
              intro Ξ h
              simp only [BCValueAllFrozenDeep] at h ⊢
              exact ⟨h.1, hf Ξ h.2⟩
            · obtain ⟨α, initial, rfl⟩ := hsl
              have hn : BC.SharedSubtype D Δ.toBC Γ (.shrLoan α initial) initial :=
                .shrLoanLeft rfl rfl (.refl rfl)
              have hvinner := hview.trans hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr) hn
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                  (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl
                  (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hsub)
                  hwholeAccess hT hc hp hwrite
              refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
                .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
                fun Ξ h => ⟨h.1, hv Ξ h.2⟩, ?_, .shrLoan hctor⟩
              intro Ξ h
              simp only [BCValueAllFrozenDeep] at h ⊢
              exact ⟨h.1, hf Ξ h.2⟩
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
              hsub.constructor_common_refinement_of_subtype hD hT hc hw
            exact ⟨Ω₁, w, _, hprep, hr₁, hview₁, hbelow, htarget, hvalid,
              fun Γ' hf => hf.constructor hD hT hc hw,
              .legacy (BC.ConstructorRefines.fold hT hc)⟩
        | lit l | var name | tuple fields | box inner
        | mutBorrow α promise current | shrBorrow α inner | bot inner | resBorrow =>
            have hh := sharedAdtHead_back hsub rfl
            cases hh
        | resLoan α promise current β future =>
            have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hfold := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hsub
            obtain ⟨Ω₁, w, hprep, hr₁, hcons, hi, hbc⟩ :=
              Call.prepare_shared_constructor_supported hinv hp hr hT hfold
            obtain ⟨w', hr', hold⟩ := hprep.preparation.shared_observation hinv hr hview
            cases hr'.det hr₁
            have hwf₁ : Env.WellFormedAndLive D Δ Γ S Ω₁ := by
              simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
            obtain ⟨η, hctor, hv, ht⟩ := hold.constructor_pullback
              hwf₁ hr₁ hw hl₀ hl hsub (.fold hT hc) hcons
            obtain ⟨hvalid, hfrozen⟩ := hctor.initial_support hwf.declsWf hw
            exact ⟨Ω₁, w, η, hprep, hr₁, hv, hctor.sharedSubtype hwf.declsWf hw,
              ht, hvalid, hfrozen, .legacy hctor⟩
        | cons U n υs fields =>
            have he := hsub.toShape
            simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
            cases he.1
            have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hfold := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hsub
            obtain ⟨Ω₁, w, hprep, hr₁, hcons, hi, hbc⟩ :=
              Call.prepare_shared_constructor_supported hinv hp hr hT hfold
            obtain ⟨w', hr', hold⟩ := hprep.preparation.shared_observation hinv hr hview
            have heq := hr'.det hr₁
            subst w'
            have hwf₁ : Env.WellFormedAndLive D Δ Γ S Ω₁ := by
              simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
            have hindex := hold.cons_index_eq hwf₁ hr₁ hcons
            subst n
            exact (hready (hsub.constructor_target hwf.declsWf hT hw)).elim
        | mutLoan α inner =>
            obtain ⟨hdead, hinner⟩ := hsub.mutLoan_adt_inv
            have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hviewInner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hdead (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hviewInner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hinner
                (.base rfl rfl rfl) hT hc hp (.base rfl rfl)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb,
              .mutLoanDeadLeft rfl rfl hdead ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan_of_dead hdead hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            have hinner : BC.SharedSubtype D Δ.toBC Γ inner (.adt T αs τs) :=
              .transRule (.shrLoanRight rfl rfl (.refl rfl)) hsub
            have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
              simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
            have hviewInner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hviewInner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hinner
                (.base rfl rfl rfl) hT hc hp (.base rfl rfl)
            have hctor' : BC.SourceConstructorRefines D Γ (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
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
        have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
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
                subst v
                cases ht
                have hrchild := hr.append (Read.derefBox rfl rfl (.base rfl rfl))
                have hpchild := hp.box_step
                obtain ⟨nextFuel, hnextFuel⟩ :=
                  hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                simp only [BC.Value.AllValidLifetimes] at hl₀ hl
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported hnextFuel hinv hrchild hchild
                    (BC.Value.WellFormed.box_iff.mp hw) hl₀ hl hsinner hacc hT hc hpchild hwrite₁
                obtain ⟨w', hrroot⟩ := hprep.preparation.read_box hr
                have heq := (hrroot.append (Read.derefBox rfl rfl (.base rfl rfl))).det hr₁
                subst w'
                have hctor' : BC.SourceConstructorRefines D Γ (.box inner) (.box η) :=
                  .box hctor
                refine ⟨Ω₁, .box w, .box η, hprep, hrroot, .box rfl rfl hv₁,
                  .box rfl rfl hb, .box rfl rfl ht, hv, ?_, hctor'⟩
                intro Γ' h
                simp only [BCValueAllFrozenDeep] at h ⊢
                exact hf Γ' h
            | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
            | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
            | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
                obtain ⟨e, child, hdesc⟩ :
                    ∃ e child, v.sharedPreparationChild = some (e, child) := by
                  subst v
                  exact ⟨_, _, rfl⟩
                have hrchild := hr.append (Value.sharedPreparationChild_read hdesc)
                have hpchild := hp.sharedPreparationChild hdesc (by simp)
                have hsize := Value.sharedPreparationChild_size hdesc
                have hvchild : SharedSubtypeVT D Δ Γ S child (.box inner) := by
                  subst v
                  simp only [Value.sharedPreparationChild, Value.preparationChild,
                    Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                    hinv hrchild hvchild hw hl₀ hl hsub
                    (.derefBox rfl rfl rfl hacc) hT hc hpchild
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs hwt =>
                subst v
                obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild) (hwf.guardsKnown hrchild)
                  (hwf.sharedSubtype_refl hrchild rfl) himage hwt
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hrchild hvchild hw hl₀ hl hsub
                    (.derefBox rfl rfl rfl hacc) hT hc hpchild
                    (.derefBox rfl rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                    himage hl₀ hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead Γ _ :=
                  UsableSharedLifetime.not_dead
                    ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                exact (hn hs.mutLoan_box_inv.1).elim
            | ifThenElseElim he hchild hother =>
                subst v
                exact hp.not_conditional_adt.elim
            | ifThenElseKnownElim he hg hs =>
                subst v
                exact hp.not_conditional_adt.elim
            | ifThenElseKnownIntroTrue ht hg hs hcompat hwt
            | ifThenElseKnownIntroFalse ht hg hs hcompat hwt =>
                cases ht
            | symbolicElim he ht hs | symbolicSubtype he ht hs
            | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                cases ht
            | lit hv ht => simp only [reduceCtorEq] at ht
            | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
            | cyclicResBorrow | activatedResBorrow | activatedResLoan
            | resLoanDeadRight | resBorrowDeadRight
            | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
                simp_all only [reduceCtorEq]
            | resBorrow hv hle hge hm hc hs =>
                subst v
                exact (UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                  (rss_constructor_resBorrow_dead hs hl₀ trivial)).elim
            | resLoan hv hge hle hc hs hm hb hwt =>
                subst v
                exact (UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).2.2.1, hle⟩
                  (rss_constructor_resLoan_dead hb hl₀ trivial)).elim
            | cyclicResLoan hv hle hm hs =>
                subst v
                exact (UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                  (rss_constructor_mutLoan_dead hs hl₀ trivial)).elim
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_box_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.derefBox rfl rfl rfl hacc) hT hc hp (.derefBox rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resBorrow =>
            obtain ⟨inner, he, hn, hs⟩ := hsub.box_source_view hw
            cases he
        | resLoan α promise current β future =>
            obtain ⟨inner, he, hn, hs⟩ := hsub.box_source_view hw
            have hsmall := BC.Value.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Value.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb := (hn.wellFormed_iff hwf.declsWf).mp hw
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl
                (.box rfl rfl hs) (.derefBox rfl rfl rfl hacc) hT hc hp
                (.derefBox rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_box_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.derefBox rfl rfl rfl hacc) hT hc hp (.derefBox rfl rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D Γ (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner =>
            obtain ⟨_, he, _⟩ := hsub.box_source (by intros; simp) (by intros; simp) (by intros; simp)
            cases he
    | derefMutBorrow hv hQ hPi hk hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | mutBorrow α promise inner =>
            obtain ⟨hge, hcompat, hsinner⟩ := hsub.mutBorrow_live_inv hwf.declsWf hw hl.1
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
                      shared_access_preparation_fuel_supported hnextFuel hinv hrchild hchild
                        (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2
                        hl₀.2.2 hl.2.2 hsinner hacc hT hc hpchild hwrite₁
                    obtain ⟨w', hrroot⟩ := hprep.preparation.read_mutBorrow hr
                    have heq :=
                      (hrroot.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))).det hr₁
                    subst w'
                    have hctor' :
                        BC.SourceConstructorRefines D Γ (.mutBorrow (some a) promise inner)
                          (.mutBorrow (some a) promise η) :=
                      .mutBorrow hctor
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
                        SharedSubtypeVT D Δ Γ S child (.mutBorrow (some a) promise inner) := by
                      subst v
                      simp only [Value.sharedPreparationChild, Value.preparationChild,
                        Option.some.injEq, Prod.mk.injEq] at hdesc
                      obtain ⟨rfl, rfl⟩ := hdesc
                      exact hs
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                        hinv hrchild hvchild hw hl₀ hl
                        hsub (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefMutBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨root, hrroot, hvroot⟩ :=
                      hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                    exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                | cyclicMutLoan hv hm hs hwt =>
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
                    have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild) (hwf.guardsKnown hrchild)
                      (hwf.sharedSubtype_refl hrchild rfl) himage hwt
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hnextFuel hborrow)
                        hinv hrchild hvchild hw hl₀ hl hsub
                        (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefMutBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                      Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                        himage hl₀ hprep hr₁ hv₁ hctor
                    exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                | cyclicMutBorrow hv ht hge hc hs =>
                    subst v
                    exact hp.not_cyclicMutBorrow_adt.elim
                | cyclicResBorrow hv ht hborrowLife hm hfutureCompat hs hwt =>
                    subst v
                    cases ht
                    obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hloan, hpchild⟩ := hp.crb_step
                    obtain ⟨π_l', vis', β_l', f_l', ts_l', current', hloan', htyped, hfuture⟩ :=
                      hwf.crbToCrl hr
                    have hpath := hwf.toWellFormed.loanUnique hloan hloan' rfl rfl
                    subst π_l'
                    cases hloan.det hloan'
                    have hrchild := hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
                    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
                    have hwchild := Env.wellFormed_read_at hwf.bindingsWf hrchild
                    have hbase : ResolvedSharedSubtype D Δ.toBC Γ S _ inner :=
                      BC.SharedSubtype.transRule
                        (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S
                          ((hlocal.2.2.1.mem_subtype hm).toShared hwf.declsWf hlocal.2.2.2.2.1)
                          hlocal.2.2.2.2.1) hs
                    have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf hwchild
                      (hwf.guardsKnown hrchild) (hwf.sharedSubtype_refl hrchild rfl)
                      (BC.SharedSubtype.transRule
                        (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S
                          (htyped.toShared hwf.declsWf hwchild.toBC) hwchild.toBC) hbase)
                      (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, htarget, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hrchild hvchild
                        (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2
                        hl₀.2.2 hl.2.2 hsinner hacc hT hc hpchild hwrite₁
                    obtain ⟨Ω₂, base₂, suffix₂, hprep₂, hr₂, hbase₂⟩ :=
                      hprep.finish_reserved_current hinv hr hloan hbase hl₀.2.2 hr₁ hv₁ hctor
                    refine ⟨Ω₂, _, .mutBorrow (some a) promise η, hprep₂, hr₂,
                      .cyclicResBorrow rfl rfl hborrowLife List.mem_cons_self hfutureCompat hbase₂ ?_,
                      .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hb,
                      .mutBorrow rfl rfl hge hcompat htarget,
                      fun Ξ h => ⟨h.1, h.2.1, hv Ξ h.2.2⟩, ?_, .mutBorrow hctor⟩
                    · have hww := BC.Value.WellFormed.mutBorrow_iff.mp hw
                      have hwη := (BC.SharedSubtype.wellFormed_iff hwf.declsWf hb).mpr hww.2.2
                      exact BC.Value.WellFormed.mutBorrow_iff.mpr
                        ⟨hww.1.trans (hb.toCompat_target hwf.declsWf hww.2.2).symm, hww.2.1, hwη⟩
                    · intro Ξ h
                      simp only [BCValueAllFrozenDeep] at h ⊢
                      exact ⟨h.1, h.2.1, hf Ξ h.2.2⟩
                | deadMutBorrow hv ht hge hc hs hwt =>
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
                    simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                    exact (hn (hs.mutLoan_mutBorrow_live_inv hl₀.1).1).elim
                | ifThenElseElim he hchild hother =>
                    subst v
                    exact hp.not_conditional_adt.elim
                | ifThenElseKnownElim he hg hs =>
                    subst v
                    exact hp.not_conditional_adt.elim
                | ifThenElseKnownIntroTrue ht hg hs hcompat hwt
                | ifThenElseKnownIntroFalse ht hg hs hcompat hwt =>
                    cases ht
                | symbolicElim he ht hs | symbolicSubtype he ht hs
                | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                    cases ht
                | lit hv ht => simp only [reduceCtorEq] at ht
                | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan
                | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
                | activatedResBorrow | activatedResLoan | resLoanDeadRight | resBorrowDeadRight
                | shrBorrowDeadRight => simp_all only [reduceCtorEq]
                | resBorrow hv hle hge hm hc hs =>
                    subst v
                    exact (UsableSharedLifetime.not_dead
                      ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                      (rss_constructor_resBorrow_dead hs hl₀ trivial)).elim
                | resLoan hv hge hle hc hs hm hb hwt =>
                    subst v
                    exact (UsableSharedLifetime.not_dead
                      ⟨_, (hwf.allLive_of_envRead hr).2.2.1, hle⟩
                      (rss_constructor_resLoan_dead hb hl₀ trivial)).elim
                | cyclicResLoan hv hle hm hs =>
                    subst v
                    exact (UsableSharedLifetime.not_dead
                      ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                      (rss_constructor_mutLoan_dead hs hl₀ trivial)).elim
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_mutBorrow_live_inv hl.1
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefMutBorrow rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resLoan α promise current β future =>
            obtain ⟨a, p, inner, he, hn, hge, hc', hs⟩ :=
              hsub.mutBorrow_source_view hwf.declsWf hw hl.1
            have hsmall := BC.Value.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Value.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb := (hn.wellFormed_iff hwf.declsWf).mp hw
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl
                (.mutBorrow rfl rfl hge hc' hs)
                (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefMutBorrow rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | resBorrow α promise β future =>
            obtain ⟨a, p, inner, he, hn, hge, hc', hs⟩ :=
              hsub.mutBorrow_source_view hwf.declsWf hw hl.1
            have hsmall := BC.Value.accessHead_size_le (.resBorrow α promise β future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Value.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb := (hn.wellFormed_iff hwf.declsWf).mp hw
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl
                (.mutBorrow rfl rfl hge hc' hs)
                (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefMutBorrow rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_mutBorrow_live_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.derefMutBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefMutBorrow rfl rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D Γ (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | box inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner =>
            obtain ⟨_, _, _, he, _⟩ := hsub.mutBorrow_source hwf.declsWf hw hl.1
              (by intros; simp) (by intros; simp)
              (by intros; simp) (by intros; simp)
            cases he
    | derefSharedBorrow hv hQ hPi hk hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := hwrite.cons_inv
        have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | shrBorrow α inner =>
            obtain ⟨hge, hsinner⟩ := hsub.shrBorrow_live_inv hl.1
            cases α with
            | none => exact (hge.not_le_none hl.1).elim
            | some a =>
                cases hview with
                | @shrBorrow _ _ _ _ id projections initialLife initial currentLife storedCurrent
                    targetLife targetInner he ht hle hs hwt =>
                    subst v
                    cases ht
                    obtain ⟨π_l, π_p, vis, β, loan, child, hloan, hloanLife, hpref,
                        hrchild, hvstored, hpchild⟩ :=
                      hp.shared_link_suffix hwf.toWellFormed hr
                    have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild) (hwf.guardsKnown hrchild)
                      hvstored hs (BC.Value.WellFormed.shrBorrow_iff.mp hw)
                    obtain ⟨nextFuel, hnextFuel⟩ :=
                      hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported hnextFuel hinv hrchild hvchild
                        (BC.Value.WellFormed.shrBorrow_iff.mp hw) hl₀.2 hl.2
                        hsinner hacc hT hc hpchild hwrite₁
                    obtain ⟨initial₁, current₁, hrborrow₁, -, hbelowCurrent⟩ :=
                      hprep.preparation.read_sharedBorrow hinv hr
                    have hfinish :
                        ∃ Ω₂ initial₂ current₂, Call.SupportedMatchPreparation D Δ Γ S Ω₁ Ω₂ ∧
                          EnvRead Ω₂ pre
                            (.shrBorrow id projections initialLife initial₂ currentLife current₂) ∧
                          ResolvedSharedSubtype D Δ.toBC Γ S initial₂ η := by
                      have hinv₁ := hprep.refinement.preserves hinv
                      have hwf₁ : Env.WellFormedAndLive D Δ Γ S Ω₁ := by
                        simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
                      have hwi := (Env.wellFormed_read_at hwf₁.bindingsWf hrborrow₁).2.2.1
                      by_cases hdone : BC.SharedSubtype D Δ.toBC Γ initial₁ η
                      · exact ⟨Ω₁, initial₁, current₁, .refl Ω₁, hrborrow₁,
                          ResolvedSharedSubtype.of_sharedSubtype hwf₁.declsWf S hdone hwi⟩
                      · have hli := (hwf₁.allLive_of_envRead hrborrow₁).2.1
                        have hleη := hv Γ hl₀.2
                        /- S-migration hole H-SAP: `CheckedDirectRefine` now only keeps the
                           resolved initial bound `⌊initial₁⌋_S ⊑ ⌊initial⌋_S`, and the stored
                           shared-borrow bound `hs` is resolved too, but the constructor
                           pullback below (`source_constructor_pullback`, `hdone`) is stated
                           over the raw bound `initial₁ ⊑ inner`.  Closing it needs the
                           resolved-form constructor pullback (see H-SCP). -/
                        have hbi : BC.SharedSubtype D Δ.toBC Γ initial₁ inner := sorry
                        have hchanged : η ≠ inner := by
                          intro heq
                          subst η
                          exact hdone hbi
                        obtain ⟨depth, hdepth⟩ := hctor.sourceDepth_of_ne hchanged
                        obtain ⟨loan₁, hloan₁, hpref₁⟩ :=
                          hprep.preparation.shared_prefix hloan hpref hr₁
                        obtain ⟨π_f, π_i, vis_i, β_i, loan_i, child_i, hloan_i, hle_i,
                            hpref_i, hview_i⟩ := hwf₁.sbToSl hrborrow₁
                        cases hwf₁.toWellFormed.slUnique hloan₁ hloan_i
                        cases hloan₁.det hloan_i
                        have hcompare := hpref₁.prefix_compare hwf₁.toWellFormed hpref_i
                        have hri := hpref_i.read_endpoint
                          (hloan₁.append (Read.shrLoan rfl rfl (.base rfl rfl)))
                        have hbase_w := hv₁.trans hwf₁.declsWf
                          (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hb
                        have hbase_i := hview_i.trans hwf₁.declsWf
                          (Env.wellFormed_read_at hwf₁.bindingsWf hri) hbi
                        have hcommon :
                            ∃ π_m merged,
                              PlaceEval Γ Ω₁ (π_l ++ [PathElem.loan]) loan₁ projections
                                (.deref initialLife) merged π_m ∧
                              SharedSubtypeVT D Δ Γ S merged initial₁ ∧
                              SharedSubtypeVT D Δ Γ S merged η := by
                          rcases hcompare with hforward | hbackward
                          · exact ⟨π_i, child_i, hpref_i, hview_i,
                              hforward.sharedCore_observation_forward hwf₁ hinv₁.borrowDepAcyclic
                                rfl hr₁ hl₀.2 hdepth hbase_w hbase_i hv₁⟩
                          · exact ⟨π_p, w, hpref₁,
                              hbackward.sharedCore_observation_forward hwf₁ hinv₁.borrowDepAcyclic
                                rfl hri hl₀.2 hdepth hbase_i hbase_w hview_i, hv₁⟩
                        obtain ⟨π_m, merged, hpref_m, hview_m, hη_m⟩ := hcommon
                        have hr_m := hpref_m.read_endpoint
                          (hloan₁.append (Read.shrLoan rfl rfl (.base rfl rfl)))
                        have hmerge :
                            ∃ ζ, BC.SourceConstructorRefines D Γ initial₁ ζ ∧
                              SharedSubtypeVT D Δ Γ S merged ζ ∧
                              BC.SharedSubtype D Δ.toBC Γ ζ η := by
                          exact SharedSubtypeVT.source_constructor_pullback
                            hwf₁ hinv₁.borrowDepAcyclic hr_m hwi hli hl₀.2 hbi hctor hview_m hη_m
                        obtain ⟨ζ, hζ, hvζ, hbζ⟩ := hmerge
                        obtain ⟨hlζ, hfζ⟩ := hζ.initial_support hwf₁.declsWf hwi
                        have hlink :
                            (Value.shrBorrow id projections initialLife ζ currentLife current₁).SharedBorrowLinked
                              D Δ Γ S Ω₁ := by
                          intro R id' P' γ₀ initial' γ current' hread
                          obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
                          cases heq
                          exact ⟨π_l, π_m, vis, β, loan₁, merged, hloan₁,
                            hloanLife, hpref_m, hvζ⟩
                        obtain ⟨Ω₂, hw₂⟩ := hrborrow₁.write_exists
                          (new := .shrBorrow id projections initialLife ζ currentLife current₁)
                        have hζbelow := hζ.sharedSubtype (Γ := Γ) hwf₁.declsWf hwi
                        have href₂ := hw₂.initialRefine hinv₁ hrborrow₁
                          hζbelow hlζ (hfζ Γ) hlink
                        have hprep₂ : Call.SupportedInitialPreparation D Δ Γ S Ω₁ Ω₂ :=
                          ⟨⟨href₂, hw₂.initialViews_at hrborrow₁
                              (ResolvedSharedSubtype.of_sharedSubtype_target hwf₁.declsWf hζbelow hwi),
                            hw₂.curFrame_bindings_length⟩,
                            Call.initial_write_support hlζ hfζ hrborrow₁ hw₂⟩
                        exact ⟨Ω₂, ζ, current₁, .initial hprep₂, hw₂.read_written,
                          ResolvedSharedSubtype.of_sharedSubtype hwf₁.declsWf S hbζ
                            ((hζbelow.wellFormed_iff hwf₁.declsWf).mpr hwi)⟩
                    obtain ⟨Ω₂, initial₂, current₂, hprep₂, hr₂, hsupport⟩ := hfinish
                    have hctor' :
                        BC.SourceConstructorRefines D Γ (.shrBorrow (some a) inner)
                          (.shrBorrow (some a) η) :=
                      .shrBorrow hctor
                    refine ⟨Ω₂, _, .shrBorrow (some a) η, hprep.trans hprep₂, hr₂,
                      .shrBorrow rfl rfl hle hsupport ?_,
                      .shrBorrow rfl rfl (.refl rfl) hb,
                      .shrBorrow rfl rfl hge ht,
                      fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
                    · exact BC.Value.WellFormed.shrBorrow_iff.mpr
                        ((BC.SharedSubtype.wellFormed_iff hwf.declsWf hb).mpr
                          (BC.Value.WellFormed.shrBorrow_iff.mp hw))
                    · intro Γ' h
                      simp only [BCValueAllFrozenDeep] at h ⊢
                      exact ⟨h.1, hf Γ' h.2⟩
                | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs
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
                    have hvchild : SharedSubtypeVT D Δ Γ S child (.shrBorrow (some a) inner) := by
                      subst v
                      simp only [Value.sharedPreparationChild, Value.preparationChild,
                        Option.some.injEq, Prod.mk.injEq] at hdesc
                      obtain ⟨rfl, rfl⟩ := hdesc
                      exact hs
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                        hinv hrchild hvchild hw hl₀ hl hsub
                        (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefShrBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨root, hrroot, hvroot⟩ :=
                      hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                    exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
                | cyclicMutLoan he hm hs hwt =>
                    subst v
                    obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
                    rw [Value.PreparationFuel] at hFuel
                    obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                    have hsmall := nextFuel.isLt
                    have hrchild := hborrow.append
                      (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                    have himage :=
                      hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                    have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                      (Env.wellFormed_read_at hwf.bindingsWf hrchild) (hwf.guardsKnown hrchild)
                      (hwf.sharedSubtype_refl hrchild rfl) himage hwt
                    obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                      shared_access_preparation_fuel_supported (hnextFuel hborrow)
                        hinv hrchild hvchild hw hl₀ hl hsub
                        (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hpchild
                        (.derefShrBorrow rfl rfl rfl hwrite₁)
                    obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                      Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                        himage hl₀ hprep hr₁ hv₁ hctor
                    exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
                | deadShrBorrow hv ht hge hs hwt =>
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
                    simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                    exact (hn (hs.mutLoan_shrBorrow_live_inv hl₀.1).1).elim
                | ifThenElseElim he hchild hother =>
                    subst v
                    exact hp.not_conditional_adt.elim
                | ifThenElseKnownElim he hg hs =>
                    subst v
                    exact hp.not_conditional_adt.elim
                | ifThenElseKnownIntroTrue ht hg hs hcompat hwt
                | ifThenElseKnownIntroFalse ht hg hs hcompat hwt =>
                    cases ht
                | symbolicElim he ht hs | symbolicSubtype he ht hs
                | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                    cases ht
                | lit hv ht => simp only [reduceCtorEq] at ht
                | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | fakeMutLoan
                | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
                | cyclicResBorrow | activatedResBorrow | activatedResLoan
                | resLoanDeadRight | resBorrowDeadRight
                | mutBorrowDeadRight => simp_all only [reduceCtorEq]
                | resBorrow hv hle hge hm hc hs =>
                    subst v
                    exact (UsableSharedLifetime.not_dead
                      ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                      (rss_constructor_resBorrow_dead hs hl₀ trivial)).elim
                | resLoan hv hge hle hc hs hm hb hwt =>
                    subst v
                    exact (UsableSharedLifetime.not_dead
                      ⟨_, (hwf.allLive_of_envRead hr).2.2.1, hle⟩
                      (rss_constructor_resLoan_dead hb hl₀ trivial)).elim
                | cyclicResLoan hv hle hm hs =>
                    subst v
                    exact (UsableSharedLifetime.not_dead
                      ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                      (rss_constructor_mutLoan_dead hs hl₀ trivial)).elim
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_shrBorrow_live_inv hl.1
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefShrBorrow rfl rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resBorrow =>
            obtain ⟨a, inner, he, hn, hs⟩ := hsub.shrBorrow_source_view hw hl.1
            cases he
        | resLoan α promise current β future =>
            obtain ⟨a, inner, he, hn, hge, hs⟩ := hsub.shrBorrow_source_view hw hl.1
            have hsmall := BC.Value.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Value.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb := (hn.wellFormed_iff hwf.declsWf).mp hw
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl
                (.shrBorrow rfl rfl hge hs)
                (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefShrBorrow rfl rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_shrBorrow_live_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.derefSharedBorrow rfl rfl rfl hk hacc) hT hc hp
                (.derefShrBorrow rfl rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D Γ (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | tuple fields | box inner | mutBorrow α promise inner
        | adt U βs τs | cons U n τs fields | bot inner =>
            obtain ⟨_, _, he, _⟩ := hsub.shrBorrow_source hl.1
              (by intros; simp) (by intros; simp) (by intros; simp)
            cases he
    | enterMutableLoan hv hd hQ hPi hacc =>
        subst σ
        subst Q
        subst Pi
        obtain ⟨σ₁, rfl, hwrite₁⟩ := BC.Write.mutLoan_output hwrite
        have hD := hinv.core.wellFormedAndLive.declsWf
        have hsub₁ := BC.SharedSubtype.trans hD hw hsub
          (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
        obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
          shared_access_preparation_fuel_supported hFuel hinv hr hview hw hl₀ hl.2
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
          shared_access_preparation_fuel_supported hFuel hinv hr hview hw hl₀ hl.2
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
        have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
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
            | @tuple _ _ _ _ values types hv ht hlenV hcomponents =>
                subst v
                cases ht
                have hiValue : i < values.length := by omega
                have hrchild := hr.append
                  (Read.fieldTuple rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))
                have hpchild := hp.tuple_step (List.getElem?_eq_getElem hiValue)
                obtain ⟨nextFuel, hnextFuel⟩ :=
                  hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported hnextFuel hinv hrchild
                    (hcomponents i hiValue)
                    ((BC.Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
                    (BC.Values.AllValidLifetimes.getElem hl₀ i hiInitial)
                    (BC.Values.AllValidLifetimes.getElem hl i hiCurrent)
                    (hfields i hiInitial) hacc hT hc hpchild hwrite₁
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_tuple hinv hr hwhole hiInitial hr₁ hv₁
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
                exact ⟨Ω₁, root, _, hprep, hrroot, hvroot, hctor'.sharedSubtype hwf.declsWf hw,
                  htarget, hlift, hfreeze, hctor'⟩
            | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs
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
                have hvchild : SharedSubtypeVT D Δ Γ S child (.tuple initialFields) := by
                  subst v
                  simp only [Value.sharedPreparationChild, Value.preparationChild,
                    Option.some.injEq, Prod.mk.injEq] at hdesc
                  obtain ⟨rfl, rfl⟩ := hdesc
                  exact hs
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hFuel.sharedChild hdesc)
                    hinv hrchild hvchild hw hl₀ hl
                    hsub (.fieldTuple rfl hget rfl rfl hacc) hT hc hpchild
                    (.fieldTuple rfl hget rfl rfl hwrite₁)
                obtain ⟨root, hrroot, hvroot⟩ :=
                  hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
                exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
            | cyclicMutLoan hv hm hs hwt =>
                subst v
                obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
                rw [Value.PreparationFuel] at hFuel
                obtain ⟨nextFuel, hnextFuel⟩ := hFuel
                have hsmall := nextFuel.isLt
                have hrchild := hborrow.append
                  (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
                have himage :=
                  hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
                have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                  (Env.wellFormed_read_at hwf.bindingsWf hrchild) (hwf.guardsKnown hrchild)
                  (hwf.sharedSubtype_refl hrchild rfl) himage hwt
                obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                  shared_access_preparation_fuel_supported (hnextFuel hborrow)
                    hinv hrchild hvchild hw hl₀ hl hsub
                    (.fieldTuple rfl hget rfl rfl hacc) hT hc hpchild
                    (.fieldTuple rfl hget rfl rfl hwrite₁)
                obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                  Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                    himage hl₀ hprep hr₁ hv₁ hctor
                exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
            | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
                subst v
                have hn : ¬ BC.LftDead Γ _ :=
                  UsableSharedLifetime.not_dead
                    ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                exact (hn hs.mutLoan_tuple_inv.1).elim
            | ifThenElseElim he hchild hother =>
                subst v
                exact hp.not_conditional_adt.elim
            | ifThenElseKnownElim he hg hs =>
                subst v
                exact hp.not_conditional_adt.elim
            | ifThenElseKnownIntroTrue ht hg hs hcompat hwt
            | ifThenElseKnownIntroFalse ht hg hs hcompat hwt =>
                cases ht
            | symbolicElim he ht hs | symbolicSubtype he ht hs
            | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
                cases ht
            | lit hv ht => simp only [reduceCtorEq] at ht
            | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
            | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons | bot
            | cyclicResBorrow | activatedResBorrow | activatedResLoan
            | resLoanDeadRight | resBorrowDeadRight
            | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
                simp_all only [reduceCtorEq]
            | resBorrow hv hle hge hm hc hs =>
                subst v
                exact (UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                  (rss_constructor_resBorrow_dead hs hl₀ trivial)).elim
            | resLoan hv hge hle hc hs hm hb hwt =>
                subst v
                exact (UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).2.2.1, hle⟩
                  (rss_constructor_resLoan_dead hb hl₀ trivial)).elim
            | cyclicResLoan hv hle hm hs =>
                subst v
                exact (UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                  (rss_constructor_mutLoan_dead hs hl₀ trivial)).elim
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_tuple_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldTuple rfl hget rfl rfl hacc) hT hc hp
                (.fieldTuple rfl hget rfl rfl hwrite₁)
            refine ⟨Ω₁, w, .mutLoan α η, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self Γ α)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resBorrow =>
            obtain ⟨fields, he, hn, hs⟩ := hsub.tuple_source_view hw
            cases he
        | resLoan α promise current β future =>
            obtain ⟨fields, he, hn, hs⟩ := hsub.tuple_source_view hw
            have hsmall := BC.Value.accessHead_size_lt_resLoan
              (α := α) (p := promise) (c := current) (β := β) (f := future)
            rw [he] at hsmall
            simp at hsmall
            have hlb := BC.Value.accessHead_allLive hl₀
            rw [he] at hlb
            have hwb := (hn.wellFormed_iff hwf.declsWf).mp hw
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            have hsub' : BC.SharedSubtype D Δ.toBC Γ (.tuple fields) (.tuple currentFields) :=
              .tuple rfl rfl hs.length_eq
                (fun j hj => hs.get hj (by simpa only [hs.length_eq] using hj))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb hwb hlb hl
                hsub' (.fieldTuple rfl hget rfl rfl hacc) hT hc hp
                (.fieldTuple rfl hget rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hlb hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | shrLoan α inner =>
            have hs := hsub.shrLoan_tuple_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldTuple rfl hget rfl rfl hacc) hT hc hp
                (.fieldTuple rfl hget rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D Γ (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, .shrLoan α η, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | lit l | var x | box inner | mutBorrow α promise inner | shrBorrow α inner
        | adt U βs τs | cons U n τs fields | bot inner =>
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
        have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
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
            (hvcons : SharedSubtypeVT D Δ Γ S v (.cons rootT rootN υs initialFields)) :
            ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ S Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
              SharedSubtypeVT D Δ Γ S w η ∧ BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
              BC.SharedSubtype D Δ.toBC Γ η
                (.cons rootT rootN currentτs (currentFields.set i σ₁)) ∧
              (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
              (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
              BC.SourceConstructorRefines D Γ τ₀ η := by
          have hbelow : BC.SharedSubtype D Δ.toBC Γ
              (.cons rootT rootN υs initialFields) τ₀ :=
            hctorBase.sharedSubtype hwf.declsWf hw
          have hwe := (hbelow.wellFormed_iff hwf.declsWf).mpr hw
          have hle := hvalid Γ hl₀
          have hiInitial : i < initialFields.length := by omega
          have hwhole := hvcons
          cases hvcons with
          | cons hv ht hlenτ hh hlenV hcomponents =>
              subst v
              cases ht
              rename_i flag αv τv values
              have hiValue : i < values.length := by omega
              have hrchild := hr.append
                (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))
              have hpchild := hp.adt_step (List.getElem?_eq_getElem hiValue)
              obtain ⟨nextFuel, hnextFuel⟩ :=
                hpchild.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported hnextFuel hinv hrchild
                  (hcomponents i hiValue)
                  ((BC.Value.WellFormed.cons_iff.mp hwe).2.2 _ (List.getElem_mem hiInitial))
                  (BC.Values.AllValidLifetimes.getElem hle i hiInitial)
                  (BC.Values.AllValidLifetimes.getElem hl i hiCurrent)
                  (hfields i hiInitial) hacc hT hc hpchild hwrite₁
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_cons hinv hr hwhole hiInitial hr₁ hv₁
              have hown :
                  BC.Access Γ (.cons rootT rootN υs initialFields) [.field i] .immut
                    initialFields[i] [.field i] :=
                .fieldCons rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.base rfl rfl rfl)
              have hownWrite :
                  BC.Write (.cons rootT rootN υs initialFields) [.field i] η
                    (.cons rootT rootN υs (initialFields.set i η)) :=
                .fieldCons rfl (List.getElem?_eq_getElem hiInitial) rfl rfl (.base rfl rfl)
              obtain ⟨hlift, hfreeze⟩ := hown.write_initial_support hownWrite hv hf
              have htarget : BC.SharedSubtype D Δ.toBC Γ
                  (.cons rootT rootN υs (initialFields.set i η))
                  (.cons rootT rootN currentτs (currentFields.set i σ₁)) :=
                .cons rfl rfl hlenArgs hhead (by simpa using hlen)
                  (BC.SharedSubtype.set_pair hlen hfields ht)
              have hctor' := hctorBase.trans (hctor.cons_set hiInitial)
              exact ⟨Ω₁, root, _, hprep, hrroot, hvroot,
                hctor'.sharedSubtype hwf.declsWf hw, htarget,
                fun Γ' h => hlift Γ' (hvalid Γ' h),
                fun Γ' h => hfreeze Γ' (hfrozen Γ' h), hctor'⟩
          | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs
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
              have hvchild : SharedSubtypeVT D Δ Γ S child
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
                  hinv hrchild hvold hw hl₀ hl
                  hsub (.fieldCons rfl hget rfl rfl hacc) hT hc hpchild
                  (.fieldCons rfl hget rfl rfl hwrite₁)
              obtain ⟨root, hrroot, hvroot⟩ :=
                hprep.preparation.rebuild_sharedTransparent hr hdesc hr₁ hv₁
              exact ⟨Ω₁, root, η, hprep, hrroot, hvroot, hb, ht, hv, hf, hctor⟩
          | cyclicMutLoan hv hm hs hwt =>
              subst v
              obtain ⟨π_b, β, promise, current, child, hborrow, hpchild⟩ := hp.cml_step
              rw [Value.PreparationFuel] at hFuel
              obtain ⟨nextFuel, hnextFuel⟩ := hFuel
              have hsmall := nextFuel.isLt
              have hrchild := hborrow.append
                (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
              have himageCons :=
                hwf.toWellFormed.cml_payload_observation hwf.declsWf hr hborrow hm hs
              have himage := ResolvedSharedSubtype.trans_raw hwf.declsWf himageCons hbelow hwt
              have hvchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                (Env.wellFormed_read_at hwf.bindingsWf hrchild) (hwf.guardsKnown hrchild)
                (hwf.sharedSubtype_refl hrchild rfl) himage hw
              obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
                shared_access_preparation_fuel_supported (hnextFuel hborrow)
                  hinv hrchild hvchild hw hl₀ hl hsub
                  (.fieldCons rfl hget rfl rfl hacc) hT hc hpchild
                  (.fieldCons rfl hget rfl rfl hwrite₁)
              obtain ⟨Ω₂, root, hprep₂, hr₂, hv₂⟩ :=
                Call.SupportedMatchPreparation.finish_cyclic_observation hinv hr hborrow
                  himage hl₀ hprep hr₁ hv₁ hctor
              exact ⟨Ω₂, root, η, hprep₂, hr₂, hv₂, hb, ht, hv, hf, hctor⟩
          | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
              subst v
              have hn : ¬ BC.LftDead Γ _ :=
                UsableSharedLifetime.not_dead
                  ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
              simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
              exact (hn hs.mutLoan_cons_inv.1).elim
          | ifThenElseElim he hchild hother =>
              subst v
              exact hp.not_conditional_adt.elim
          | ifThenElseKnownElim he hg hs =>
              subst v
              exact hp.not_conditional_adt.elim
          | ifThenElseKnownIntroTrue ht hg hs hcompat hwt
          | ifThenElseKnownIntroFalse ht hg hs hcompat hwt =>
              cases ht
          | symbolicElim he ht hs | symbolicSubtype he ht hs
          | ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
              cases ht
          | lit hv ht => simp only [reduceCtorEq] at ht
          | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
          | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
          | cyclicResBorrow | activatedResBorrow | activatedResLoan
          | resLoanDeadRight | resBorrowDeadRight
          | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
              simp_all only [reduceCtorEq]
          | resBorrow hv hle hge hm hc hs =>
              subst v
              exact (UsableSharedLifetime.not_dead
                ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                (rss_constructor_resBorrow_dead hs (hvalid Γ hl₀) trivial)).elim
          | resLoan hv hge hle hc hs hm hb hwt =>
              subst v
              exact (UsableSharedLifetime.not_dead
                ⟨_, (hwf.allLive_of_envRead hr).2.2.1, hle⟩
                (rss_constructor_resLoan_dead hb (hvalid Γ hl₀) trivial)).elim
          | cyclicResLoan hv hle hm hs =>
              subst v
              exact (UsableSharedLifetime.not_dead
                ⟨_, (hwf.allLive_of_envRead hr).1, hle⟩
                (rss_constructor_mutLoan_dead hs (hvalid Γ hl₀) trivial)).elim
        cases τ₀ with
        | ifThenElse s left right => exact (hnoConditional s left right rfl).elim
        | symbolic s lit =>
            have he := hsub.toShape
            simp only [BC.Value.shape, reduceCtorEq] at he
        | cons U n υs fields =>
            obtain ⟨rfl, rfl, hargs, hfields⟩ := hsub.cons_components hwf.declsWf hw
            exact run hargs.length_eq
              (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
              hfields.length_eq
              (fun j hj => hfields.get hj (by simpa only [hfields.length_eq] using hj))
              (.refl _) (fun Γ' h => h) (fun Γ' h => h) hview
        | adt U βs υs =>
            obtain ⟨rfl, U_d, hd, hn, rfl, hargs, hfields⟩ :=
              hsub.folded_cons_components hwf.declsWf hw
            have hidx : 0 < U_d.constructors.length := by omega
            obtain ⟨⟨Ud, hUd, hα, _⟩, _⟩ := BC.Value.WellFormed.adt_iff.mp hw
            cases hUd.unique hd
            have hexpand : BC.SharedSubtype D Δ.toBC Γ (.adt U βs υs)
                (.cons U 0 υs (U_d.fieldTypes 0 βs υs)) :=
              .adtStruct rfl rfl hd hα.symm hn rfl (fun j hj => .refl rfl)
                rfl rfl (fun j hj => .refl rfl)
            have hvcons := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hexpand
            obtain ⟨hb, ht, hlift⟩ :=
              (BC.SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
                (Γ := Γ) (c := 0) hwf.declsWf hd hidx hw
            exact run hargs.length_eq
              (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
              hfields.length_eq
              (fun j hj => hfields.get hj (by simpa only [hfields.length_eq] using hj))
              (.legacy (BC.ConstructorRefines.fold hd hidx)) hlift
              (fun Γ' h => h.constructor hwf.declsWf hd hidx hw) hvcons
        | mutLoan α inner =>
            obtain ⟨hd, hs⟩ := hsub.mutLoan_cons_inv
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.mutLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldCons rfl hget rfl rfl hacc) hT hc hp
                (.fieldCons rfl hget rfl rfl hwrite₁)
            refine ⟨Ω₁, w, _, hprep, hr₁,
              .mutLoanRight rfl (hv₁.mono (BC.Ctx.Le.kill_self _ _)),
              .mutLoan rfl rfl (.refl rfl) hb, .mutLoanDeadLeft rfl rfl hd ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_,
              hctor.mutLoan_of_dead hd hl₀⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | shrLoan α inner =>
            have hs : BC.SharedSubtype D Δ.toBC Γ inner
                (.cons rootT rootN currentτs currentFields) :=
              .transRule (.shrLoanRight rfl rfl (.refl rfl)) hsub
            have hvinner := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview
              (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvinner
                (BC.Value.WellFormed.shrLoan_iff.mp hw) hl₀.2 hl hs
                (.fieldCons rfl hget rfl rfl hacc) hT hc hp
                (.fieldCons rfl hget rfl rfl hwrite₁)
            have hctor' : BC.SourceConstructorRefines D Γ (.shrLoan α inner) (.shrLoan α η) :=
              .shrLoan hctor
            refine ⟨Ω₁, w, _, hprep, hr₁, .shrLoanRight rfl hv₁,
              .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl ht,
              fun Γ' h => ⟨h.1, hv Γ' h.2⟩, ?_, hctor'⟩
            intro Γ' h
            simp only [BCValueAllFrozenDeep] at h ⊢
            exact ⟨h.1, hf Γ' h.2⟩
        | resLoan α promise current β future =>
            have hwparts := BC.Value.WellFormed.resLoan_iff.mp hw
            have hd := hsub.constructor_resLoan_dead rfl hl trivial
            have hn : BC.SharedSubtype D Δ.toBC Γ (.resLoan α promise current β future) future :=
              .transRule
                (.resLoan rfl rfl (.deadLe .empty) (.refl rfl)
                  (.refl rfl) (.refl rfl) (.refl rfl))
                (.transRule (.resLoanActivate rfl rfl .empty hwparts.1
                  (hwparts.1.symm.trans hwparts.2.1))
                  (.mutLoanDeadLeft rfl rfl hd (.refl rfl)))
            have hs := hsub.resLoan_cons_future hwf.declsWf hw
            have hvb := SharedSubtypeVT.trans hwf.declsWf
              (Env.wellFormed_read_at hwf.bindingsWf hr) hview hn
            obtain ⟨Ω₁, w, η, hprep, hr₁, hv₁, hb, ht, hv, hf, hctor⟩ :=
              shared_access_preparation_fuel_supported hFuel hinv hr hvb
                hwparts.2.2.2.2 hl₀.2.2.2.2 hl hs
                (.fieldCons rfl hget rfl rfl hacc) hT hc hp
                (.fieldCons rfl hget rfl rfl hwrite₁)
            obtain ⟨ζ, hrest⟩ := hprep.initial_pullback hinv hr hview hw hl₀ hl₀.2.2.2.2 hn
              hctor hr₁ hv₁ ht
            exact ⟨Ω₁, w, ζ, hprep, hr₁, hrest⟩
        | lit | var | mutBorrow | shrBorrow | box | tuple | bot | resBorrow =>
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
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    {fuel : Nat} (hFuel : v.PreparationFuel Ω fuel)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v)
    (hview : SharedSubtypeVT D Δ Γ S v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η,
      MatchPreparation D Δ Γ S Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ S w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  obtain ⟨Ω₁, w, η, hprep, hr₁, hrest⟩ :=
    shared_access_preparation_fuel_supported hFuel
      hinv hr hview hw hl₀ hl hsub hacc hT hc hp hwrite
  exact ⟨Ω₁, w, η, hprep.preparation, hr₁, hrest⟩

theorem shared_access_preparation_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ S v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, Call.SupportedMatchPreparation D Δ Γ S Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ S w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel_supported hFuel
    hinv hr hview hw hl₀ hl hsub hacc hT hc hp hwrite

theorem shared_access_preparation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {Q : Projs} {Pi : BC.PathElems}
    {τ₀ σ σ' : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs τs_v : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v) (hview : SharedSubtypeVT D Δ Γ S v τ₀)
    (hw : τ₀.WellFormed D Δ.toBC)
    (hl₀ : τ₀.AllValidLifetimes Γ) (hl : σ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (hacc : BC.Access Γ σ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write σ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) σ') :
    ∃ Ω₁ w η, MatchPreparation D Δ Γ S Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧ SharedSubtypeVT D Δ Γ S w η ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ ∧ BC.SharedSubtype D Δ.toBC Γ η σ' ∧
      (∀ Γ', τ₀.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' η) ∧
      BC.SourceConstructorRefines D Γ τ₀ η := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨fuel, hFuel⟩ := hp.preparationFuel hwf.toWellFormed ⟨_, _, _, _, _, _, rfl⟩
  exact shared_access_preparation_fuel hFuel
    hinv hr hview hw hl₀ hl hsub hacc hT hc hp hwrite

end BorrowCheck.LLBCA

end
