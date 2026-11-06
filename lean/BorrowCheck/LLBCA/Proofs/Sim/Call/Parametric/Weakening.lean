module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Parametric.BCWeakening
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

/-!
# Spike (B18, parametric callee): the LLBCα invariant under fresh type variables

SPIKE FILE — not imported by the main build (parametric callee simulation
spike, step S1).

A parametric call extends the type-variable context `Δ` with fresh names `T#`,
mapped to concretizations, with constraints only on the fresh names
(`TyVarCtx.FreshExt`). This file proves that every conjunct of the simulation
invariant `Env.SimInvariant` that mentions `Δ` survives such an extension,
*except* the proof-side `TyVarCtx.WellFormed`, which needs its clauses for the
new entries (`TyVarCtx.WellFormed.freshExt`).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `Δ'` extends `Δ` with fresh type variables: the concretizations and the
    constraints of `Δ` are kept, and every new constraint is on a name that
    `Δ` does not contain. -/
structure TyVarCtx.FreshExt (Δ Δ' : TyVarCtx) : Prop where
  types : ∀ {a : String} {τ : BC.Value}, Δ.types a = some τ → Δ'.types a = some τ
  constraints : ∀ {c : BC.TyVarConstraint}, c ∈ Δ.constraints → c ∈ Δ'.constraints
  fresh : ∀ {c : BC.TyVarConstraint}, c ∈ Δ'.constraints → Δ.Contains c.name →
    c ∈ Δ.constraints

namespace TyVarCtx.FreshExt

variable {Δ Δ' : TyVarCtx}

theorem forget (h : TyVarCtx.FreshExt Δ Δ') :
    ∀ a, BC.TyVarForget Δ.toBC a → BC.TyVarForget Δ'.toBC a :=
  fun _ ha => h.constraints ha

theorem move (h : TyVarCtx.FreshExt Δ Δ') :
    ∀ a, BC.TyVarMove Δ.toBC a → BC.TyVarMove Δ'.toBC a :=
  fun _ ha => h.constraints ha

theorem call (h : TyVarCtx.FreshExt Δ Δ') :
    ∀ a, BC.TyVarCall Δ.toBC a → BC.TyVarCall Δ'.toBC a :=
  fun _ ha => h.constraints ha

theorem contains (h : TyVarCtx.FreshExt Δ Δ') {a : String} (ha : Δ.Contains a) :
    Δ'.Contains a :=
  let ⟨τ, hτ⟩ := ha
  ⟨τ, h.types hτ⟩

theorem names (h : TyVarCtx.FreshExt Δ Δ') :
    ∀ a, a ∈ Δ.toBC.names → a ∈ Δ'.toBC.names :=
  fun _ ha => h.contains ha

/-- The only antitone use of `Δ` in the invariant: on an old name, the
    forget constraint of `Δ'` is the one of `Δ`. -/
theorem forget_back (h : TyVarCtx.FreshExt Δ Δ') {a : String} (ha : Δ.Contains a)
    (hf : TyVarForget Δ' a) : TyVarForget Δ a :=
  h.fresh hf ha

end TyVarCtx.FreshExt

variable {D : BC.DeclCtx}

theorem HasType.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (hΔ : TyVarCtx.FreshExt Δ Δ') (h : HasType D Δ Γ Α v τ) :
    HasType D Δ' Γ Α v τ :=
  BC.Subtype.tyVarMono hΔ.forget h

theorem subtypeSequence.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value} (hΔ : TyVarCtx.FreshExt Δ Δ')
    (h : subtypeSequence D Δ Γ Α τ_f τs) : subtypeSequence D Δ' Γ Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih => exact ⟨BC.Subtype.tyVarMono hΔ.forget h.1, ih h.2⟩

theorem relatedMutb.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value} (hΔ : TyVarCtx.FreshExt Δ Δ')
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) : relatedMutb D Δ' Γ α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, BC.Subtype.tyVarMono hΔ.forget h.2⟩

theorem SharedSubtypeVT.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ : BC.Value} (hΔ : TyVarCtx.FreshExt Δ Δ') (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ' Γ v τ := by
  induction h with
  | lit hv hτ hs => exact .lit hv hτ (hs.tyVarMono hΔ.forget)
  | symbolicElim hv hτ _ ih => exact .symbolicElim hv hτ ih
  | symbolicSubtype hv hτ _ ih => exact .symbolicSubtype hv hτ ih
  | ifThenElseTrue hv hτ _ hc ih =>
      exact .ifThenElseTrue hv hτ ih (hc.tyVarMono hΔ.forget)
  | ifThenElseFalse hv hτ hc _ ih =>
      exact .ifThenElseFalse hv hτ (hc.tyVarMono hΔ.forget) ih
  | var hv hτ hcontains => exact .var hv hτ (hΔ.contains hcontains)
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (hs.tyVarMono hΔ.forget)
  | tuple hv hτ hlen _ ih => exact .tuple hv hτ hlen ih
  | mutBorrow hv hτ hα hcompat _ ih =>
      exact .mutBorrow hv hτ hα (hcompat.tyVarMono hΔ.forget) ih
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      exact .cyclicMutBorrow hv hτ hα
        (hpromise.tyVarMono hΔ.forget) (hcurrent.tyVarMono hΔ.forget)
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      exact .deadMutBorrow hv hτ hα
        (hpromise.tyVarMono hΔ.forget) (hcurrent.tyVarMono hΔ.forget)
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ hα (hshared.tyVarMono hΔ.forget)
  | deadShrBorrow hv hτ hα hshared =>
      exact .deadShrBorrow hv hτ hα (hshared.tyVarMono hΔ.forget)
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv hα hmem (hshared.tyVarMono hΔ.forget)
  | cyclicMutLoan hv hmem hshared =>
      exact .cyclicMutLoan hv hmem (hshared.tyVarMono hΔ.forget)
  | resLoan hv ha hb hp _ hmem hs ih =>
      exact .resLoan hv ha hb hp ih hmem (hs.tyVarMono hΔ.forget)
  | resBorrow hv ha hb hmem hfut hs =>
      exact .resBorrow hv ha hb hmem (hfut.tyVarMono hΔ.forget) (hs.tyVarMono hΔ.forget)
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv hb hmem (hs.tyVarMono hΔ.forget)
  | cyclicResBorrow hv ht hb hmem hfut hc =>
      exact .cyclicResBorrow hv ht hb hmem (hfut.tyVarMono hΔ.forget)
        (hc.tyVarMono hΔ.forget)
  | activatedResLoan hv ht hd hp hc _ ih =>
      exact .activatedResLoan hv ht hd hp (hc.tyVarMono hΔ.forget) ih
  | activatedResBorrow hv ht _ ih => exact .activatedResBorrow hv ht ih
  | activatedResLoanSkip hv _ ih => exact .activatedResLoanSkip hv ih
  | activatedResBorrowSkip hv _ ih => exact .activatedResBorrowSkip hv ih
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv hα hmem (hshared.tyVarMono hΔ.forget)
  | fakeMutLoan hv hτ hα _ ih => exact .fakeMutLoan hv hτ hα ih
  | virtualMutLoanSkip hv _ ih => exact .virtualMutLoanSkip hv ih
  | fakeMutLoanSkip hv _ ih => exact .fakeMutLoanSkip hv ih
  | shrLoan hv hτ _ ih => exact .shrLoan hv hτ ih
  | box hv hτ _ ih => exact .box hv hτ ih
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv ih
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv ih
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ ih
  | shrLoanRight hτ _ ih => exact .shrLoanRight hτ ih
  | resLoanDeadRight hτ hdead hpc hcf _ ih =>
      exact .resLoanDeadRight hτ hdead hpc hcf ih
  | resBorrowRight hτ _ ih => exact .resBorrowRight hτ ih
  | adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen ih
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      exact .cons hv hτ hlenτ hcompat hlen ih

theorem Forgettable.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value} (hΔ : TyVarCtx.FreshExt Δ Δ')
    (h : Forgettable D Δ Γ Α inside v) : Forgettable D Δ' Γ Α inside v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ => Forgettable D Δ' Γ Α inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
      intros; rename_i he _ ht ih
      exact .ifThenElse he ih (ht.tyVarMono hΔ.forget)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case lit => intros; exact .lit (by assumption)
  case var =>
    intros; rename_i he hforget
    exact .var he (hΔ.forget _ hforget)
  case tuple =>
    intros; rename_i he _ ih
    exact .tuple he ih
  case mutBorrow =>
    intros; rename_i he hs _ ih
    exact .mutBorrow he (hs.tyVarMono hΔ.forget) ih
  case deadMutBorrow =>
    intros; rename_i he hf
    exact .deadMutBorrow he (hf.tyVarMono hΔ.forget)
  case mutLoan =>
    intros; rename_i he hf
    exact .mutLoan he (hf.tyVarMono hΔ.forget)
  case cyclicMutLoan =>
    intros; rename_i he hf
    exact .cyclicMutLoan he (hf.tyVarMono hΔ.forget)
  case cyclicMutBorrow =>
    intros; rename_i he hs hf
    exact .cyclicMutBorrow he (hs.tyVarMono hΔ.forget) (hf.tyVarMono hΔ.forget)
  case virtualMutLoan =>
    intros; rename_i he hf _ ih
    exact .virtualMutLoan he (hf.tyVarMono hΔ.forget) ih
  case fakeMutLoan =>
    intros; rename_i he hd _ ih
    exact .fakeMutLoan he hd ih
  case shrLoan =>
    intros; rename_i he hvis _ ih
    exact .shrLoan he hvis ih
  case shrBorrow => intros; exact .shrBorrow (by assumption)
  case deadShrBorrow => intros; exact .deadShrBorrow (by assumption)
  case box =>
    intros; rename_i he _ ih
    exact .box he ih
  case adt =>
    intros
    rename_i he hd hshape hlenτ' hm hlenvs hclause _ ih
    exact .adt he hd hshape hlenτ' hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.tyVarMono hΔ.forget⟩) ih
  case bot => intros; exact .bot (by assumption)
  case resLoan =>
    intros; rename_i hv ht _ hf ih
    exact .resLoan hv (ht.tyVarMono hΔ.forget) ih (hf.tyVarMono hΔ.forget)
  case resBorrow =>
    intros; rename_i hv hf
    exact .resBorrow hv (hf.tyVarMono hΔ.forget)
  case activatedResLoan =>
    intros; rename_i hv hf _ ih
    exact .activatedResLoan hv (hf.tyVarMono hΔ.forget) ih
  case activatedResBorrow =>
    intros; rename_i hv hf _ ih
    exact .activatedResBorrow hv (hf.tyVarMono hΔ.forget) ih
  case cyclicResLoan =>
    intros; rename_i hv hf
    exact .cyclicResLoan hv (hf.tyVarMono hΔ.forget)
  case cyclicResBorrow =>
    intros; rename_i hv hf
    exact .cyclicResBorrow hv (hf.tyVarMono hΔ.forget)

private theorem wfRec_ext {Δ Δ' : TyVarCtx} (hΔ : TyVarCtx.FreshExt Δ Δ') {τ : BC.Value}
    (h : BC.Value.WellFormedL D Δ.toBC τ) : BC.Value.WellFormedL D Δ'.toBC τ :=
  BC.Value.WellFormedL.tyVarMono hΔ.names h

private theorem wfRecs_ext {Δ Δ' : TyVarCtx} (hΔ : TyVarCtx.FreshExt Δ Δ')
    {τs : List BC.Value} (h : ∀ τ ∈ τs, BC.Value.WellFormedL D Δ.toBC τ) :
    ∀ τ ∈ τs, BC.Value.WellFormedL D Δ'.toBC τ :=
  fun τ hτ => wfRec_ext hΔ (h τ hτ)

/-- The function-pointer clause of `Value.WellFormed` only uses BC judgements,
    all monotone in `Δ`. -/
private theorem fnPtr_wf_ext {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hΔ : TyVarCtx.FreshExt Δ Δ')
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ' Γ Α allowDead := by
  simp only [Value.WellFormed] at hwf ⊢
  obtain ⟨f_d, hf, hlen, ⟨n, C, τs_fn, τ', he, κs, hκ, hsig, hcall, hsat⟩, hwfn, hwfτ,
    hsym, hval, hmove, hforget, hcallτ, hinst, hpin, hwf0, hshape⟩ := hwf
  refine ⟨f_d, hf, hlen, ⟨n, C, τs_fn, τ', he, κs, hκ, hsig.tyVarMono hΔ.forget,
    BC.Value.CallAt.tyVarMono hΔ.call _ hcall, hsat⟩, wfRec_ext hΔ hwfn,
    fun τ hτ => BC.Value.WellFormed.tyVarMono hΔ.names (hwfτ τ hτ), hsym, hval,
    fun j τ_j hj hc => BC.Value.isMoveable.tyVarMono hΔ.move (hmove j τ_j hj hc),
    fun j τ_j hj hc => (hforget j τ_j hj hc).tyVarMono hΔ.forget,
    fun j τ_j hj hc => BC.Value.CallAt.tyVarMono hΔ.call _ (hcallτ j τ_j hj hc),
    fun γ hγ j τ_j hj => ?_, hpin.tyVarMono hΔ.forget, wfRec_ext hΔ hwf0, hshape⟩
  obtain ⟨τ'_j, hinst', hwf', hm', hf'⟩ := hinst γ hγ j τ_j hj
  exact ⟨τ'_j, hinst', BC.Value.WellFormed.tyVarMono hΔ.names hwf',
    fun hc => BC.Value.isMoveable.tyVarMono hΔ.move (hm' hc),
    fun hc => (hf' hc).tyVarMono hΔ.forget⟩

/-- **Local well-formedness survives a fresh type-variable extension.** The
    only antitone occurrence of `Δ` (the forget clause of `Var a v`) is on an
    old name `a`, whose constraints are unchanged by freshness. -/
theorem Value.WellFormed.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hΔ : TyVarCtx.FreshExt Δ Δ')
    (hwf : v.WellFormed D Δ Γ Α allowDead) : v.WellFormed D Δ' Γ Α allowDead := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ Α allowDead → sizeOf v < n →
      v.WellFormed D Δ' Γ Α allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead _ hsize
        omega
    | succ n ih =>
        intro v Α allowDead hwf hsize
        have listKey : ∀ vs : List Value, sizeOf vs < n + 1 →
            Values.WellFormed D Δ Γ Α vs allowDead →
            Values.WellFormed D Δ' Γ Α vs allowDead := by
          intro vs
          induction vs with
          | nil => intro _ _; trivial
          | cons w ws ihTail =>
              intro hsz hws
              exact ⟨ih hws.1 (by simp at hsz; omega),
                ihTail (by simp at hsz ⊢; omega) hws.2⟩
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn τ_fn_0 => exact fnPtr_wf_ext hΔ hwf
        | ifThenElse s b w τ_i_0 τ =>
            exact ⟨ih hwf.1 (by simp at hsize; omega), wfRec_ext hΔ hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.tyVarMono hΔ.forget, wfRec_ext hΔ hwf.2.2.2.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hΔ.types hlookup, ih hwfInner (by simp at hsize; omega),
              htype.tyVarExt hΔ, hfrozen, BC.Value.WellFormed.tyVarMono hΔ.names hwfτ,
              fun hc => (hforget (hΔ.forget_back ⟨τ, hlookup⟩ hc)).tyVarExt hΔ⟩
        | tuple vs => exact listKey vs (by simp at hsize; omega) hwf
        | mutLoan _ _ _ _ _ _ =>
            obtain ⟨hle, hvis, hseq, hwff, hwfs⟩ := hwf
            exact ⟨hle, hvis, hseq.tyVarExt hΔ, wfRec_ext hΔ hwff, wfRecs_ext hΔ hwfs⟩
        | mutBorrow _ _ _ _ _ w =>
            obtain ⟨hle, hc, hpin, hw, hwfp⟩ := hwf
            exact ⟨hle, hc, hpin.tyVarMono hΔ.forget, ih hw (by simp at hsize; omega),
              wfRec_ext hΔ hwfp⟩
        | deadMutBorrow _ _ _ _ _ =>
            obtain ⟨hc, hd, hp, hcur, hpin, hcpin, hc0⟩ := hwf
            exact ⟨hc, hd, wfRec_ext hΔ hp, wfRec_ext hΔ hcur, hpin.tyVarMono hΔ.forget,
              hcpin.tyVarMono hΔ.forget, wfRec_ext hΔ hc0⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            obtain ⟨hvis, hcover, hseq, hwff, hwfs⟩ := hwf
            exact ⟨hvis, hcover, hseq.tyVarExt hΔ, wfRec_ext hΔ hwff, wfRecs_ext hΔ hwfs⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w =>
            obtain ⟨hc, hd, ht, hw, hp, hcur, hpin, hcpin, hc0⟩ := hwf
            exact ⟨hc, hd, ht.tyVarExt hΔ, ih hw (by simp at hsize; omega),
              wfRec_ext hΔ hp, wfRec_ext hΔ hcur, hpin.tyVarMono hΔ.forget,
              hcpin.tyVarMono hΔ.forget, wfRec_ext hΔ hc0⟩
        | virtualMutLoan _ _ w _ _ =>
            obtain ⟨hw, hle, ht, hseq, hfo, hwff, hwfs⟩ := hwf
            exact ⟨ih hw (by simp at hsize; omega), hle, ht.tyVarExt hΔ, hseq.tyVarExt hΔ,
              hfo.tyVarExt hΔ, wfRec_ext hΔ hwff, wfRecs_ext hΔ hwfs⟩
        | fakeMutLoan _ w => exact ih (v := w) hwf (by simp at hsize; omega)
        | shrLoan _ _ _ w => exact ⟨hwf.1, ih hwf.2 (by simp at hsize; omega)⟩
        | shrBorrow _ _ _ _ _ =>
            obtain ⟨hle, hs, h0, hτ⟩ := hwf
            exact ⟨hle, hs.tyVarMono hΔ.forget, wfRec_ext hΔ h0, wfRec_ext hΔ hτ⟩
        | deadShrBorrow _ _ _ =>
            obtain ⟨hd, hτ, hs, h0⟩ := hwf
            exact ⟨hd, wfRec_ext hΔ hτ, hs.tyVarMono hΔ.forget, wfRec_ext hΔ h0⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, hres, hs.tyVarExt hΔ, hc, hpin.tyVarMono hΔ.forget,
              wfRec_ext hΔ hp, wfRec_ext hΔ hf, wfRecs_ext hΔ hts⟩
        | activatedResBorrow =>
            obtain ⟨hr, hw, ht⟩ := hwf
            exact ⟨wfRec_ext hΔ hr, ih hw (by simp at hsize; omega), ht.tyVarExt hΔ⟩
        | cyclicResBorrow =>
            obtain ⟨hb, hcover, hc, hpin, hs, hf, hp, hts⟩ := hwf
            exact ⟨hb, hcover, hc, hpin.tyVarMono hΔ.forget, hs.tyVarExt hΔ,
              wfRec_ext hΔ hf, wfRec_ext hΔ hp, wfRecs_ext hΔ hts⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, ih hc (by simp at hsize; omega), hcp, hpf, hs.tyVarExt hΔ,
              fun hr => ⟨(hh hr).1, (hh hr).2.1.tyVarExt hΔ, (hh hr).2.2.tyVarExt hΔ⟩,
              hvis, wfRec_ext hΔ hp, wfRec_ext hΔ hf, wfRecs_ext hΔ hts⟩
        | activatedResLoan =>
            obtain ⟨hd, hr, hw, ht⟩ := hwf
            exact ⟨hd, wfRec_ext hΔ hr, ih hw (by simp at hsize; omega), ht.tyVarExt hΔ⟩
        | cyclicResLoan =>
            obtain ⟨hb, hvis, hs, hw, hfo, hf, hts⟩ := hwf
            exact ⟨hb, hvis, hs.tyVarExt hΔ, ih hw (by simp at hsize; omega),
              hfo.tyVarExt hΔ, wfRec_ext hΔ hf, wfRecs_ext hΔ hts⟩
        | box w => exact ih (v := w) hwf (by simp at hsize; omega)
        | bot vopt _ =>
            cases vopt with
            | none => exact wfRec_ext hΔ hwf
            | some w =>
                exact ⟨hwf.1.tyVarExt hΔ, hwf.2.1, ih hwf.2.2.1 (by simp at hsize; omega),
                  wfRec_ext hΔ hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, hrest⟩, hvs, hwfa⟩ := hwf
            refine ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, fun τf hτf => ?_⟩,
              listKey vs (by simp at hsize; omega) hvs, wfRecs_ext hΔ hwfa⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat, fun hc k hk hk' => (htype hc k hk hk').tyVarExt hΔ⟩
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

/-- **The proof-side type-variable invariant for an extension.** The old entries
    keep their clauses; the new entries must supply theirs (`hnew`, `hcopy`,
    `hmove`, `hforget`). For a pointer call the concretization `⌊τ_j⌋` of a new
    entry may contain `∅`, so `hnew`'s `AllFrozen` clause is the one that fails
    (see the spike report, S1). -/
theorem TyVarCtx.WellFormed.freshExt {Δ Δ' : TyVarCtx} {Γ : LftCtx}
    (h : TyVarCtx.WellFormed D Δ Γ) (hΔ : TyVarCtx.FreshExt Δ Δ')
    (hnew : ∀ {a : String} {τ : BC.Value}, Δ'.types a = some τ → ¬ Δ.Contains a →
      τ.hasNoVariable ∧ τ.symbols = ∅ ∧ τ.WellFormed D BC.TyVarCtx.empty ∧
        τ.AllFrozen Γ)
    (hcopy : ∀ {a : String}, TyVarCopy Δ' a → ¬ Δ.Contains a →
      ∃ τ, Δ'.types a = some τ ∧ BC.Copyable D BC.TyVarCtx.empty τ)
    (hmove : ∀ {a : String}, TyVarMove Δ' a → ¬ Δ.Contains a →
      ∃ τ, Δ'.types a = some τ ∧ τ.isMoveable D BC.TyVarCtx.empty)
    (hforget : ∀ {a : String}, TyVarForget Δ' a → ¬ Δ.Contains a →
      ∃ τ, Δ'.types a = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ false τ) :
    TyVarCtx.WellFormed D Δ' Γ := by
  classical
  /- An entry of `Δ'` is either an old entry (unchanged) or a new one. -/
  have hsplit : ∀ {a : String} {τ : BC.Value}, Δ'.types a = some τ →
      Δ.types a = some τ ∨ ¬ Δ.Contains a := by
    intro a τ ha
    by_cases hc : Δ.Contains a
    · obtain ⟨τ₀, hτ₀⟩ := hc
      have he := hΔ.types hτ₀
      rw [ha] at he
      cases he
      exact Or.inl hτ₀
    · exact Or.inr hc
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_, fun {a} ha => ?_,
    fun {a} ha => ?_, fun {a} ha => ?_⟩
  · rcases hsplit ha with ho | hn
    · exact h.concrete ho
    · exact (hnew ha hn).1
  · rcases hsplit ha with ho | hn
    · exact h.symbols ho
    · exact (hnew ha hn).2.1
  · rcases hsplit ha with ho | hn
    · exact h.typesWf ho
    · exact (hnew ha hn).2.2.1
  · rcases hsplit ha with ho | hn
    · exact h.frozen ho
    · exact (hnew ha hn).2.2.2
  · by_cases hc : Δ.Contains a
    · obtain ⟨τ, hτ, hcp⟩ := h.copy (hΔ.fresh ha hc)
      exact ⟨τ, hΔ.types hτ, hcp⟩
    · exact hcopy ha hc
  · by_cases hc : Δ.Contains a
    · obtain ⟨τ, hτ, hm⟩ := h.move (hΔ.fresh ha hc)
      exact ⟨τ, hΔ.types hτ, hm⟩
    · exact hmove ha hc
  · by_cases hc : Δ.Contains a
    · obtain ⟨τ, hτ, hf⟩ := h.forget (hΔ.fresh ha hc)
      exact ⟨τ, hΔ.types hτ, hf⟩
    · exact hforget ha hc

/-- **Environment well-formedness survives a fresh type-variable extension**,
    given the type-variable invariant of the extension. -/
theorem Env.WellFormed.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (hΔ : TyVarCtx.FreshExt Δ Δ')
    (hwfΔ : TyVarCtx.WellFormed D Δ' Γ) (h : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.WellFormed D Δ' Γ Ω allowDead where
  declsWf := h.declsWf
  tyVarsWf := hwfΔ
  bindingsWf := fun p hp => (h.bindingsWf p hp).tyVarExt hΔ
  mlToMb := fun hr => by
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hrb, hrel⟩ := h.mlToMb hr
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hrb, hrel.tyVarExt hΔ⟩
  mbToMl := fun hr => by
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, hrel⟩ := h.mbToMl hr
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, hrel.tyVarExt hΔ⟩
  cmlToCmb := fun hr => by
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hrb, ht⟩ := h.cmlToCmb hr
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hrb, ht.tyVarExt hΔ⟩
  cmbToCml := fun hr => by
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, ht⟩ := h.cmbToCml hr
    exact ⟨π_l, vis, α, τ_f, τs, hrl, ht.tyVarExt hΔ⟩
  rlToRb := fun hr => by
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b_0, τ_f_b, τ_s_b, hrb, hp, hf⟩ := h.rlToRb hr
    exact ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b_0, τ_f_b, τ_s_b, hrb,
      hp.tyVarMono hΔ.forget, hf.tyVarMono hΔ.forget⟩
  rbToRl := fun hr => by
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hp, hf⟩ := h.rbToRl hr
    exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl,
      hp.tyVarMono hΔ.forget, hf.tyVarMono hΔ.forget⟩
  crlToCrb := fun hr => by
    obtain ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hrb, ht, hf⟩ := h.crlToCrb hr
    exact ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hrb, ht.tyVarExt hΔ,
      hf.tyVarMono hΔ.forget⟩
  crbToCrl := fun hr => by
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, ht, hf⟩ := h.crbToCrl hr
    exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, ht.tyVarExt hΔ, hf.tyVarMono hΔ.forget⟩
  loanUnique := h.loanUnique
  borrowUnique := h.borrowUnique
  sbToSl := fun hr => by
    obtain ⟨π_l, vis, β, v_l, hrl, hle, hs⟩ := h.sbToSl hr
    exact ⟨π_l, vis, β, v_l, hrl, hle, hs.tyVarExt hΔ⟩
  symbolicAgreement := h.symbolicAgreement
  symbolicConditionalAgreement := h.symbolicConditionalAgreement
  conditionalAgreement := h.conditionalAgreement

/-- **The simulation invariant survives a fresh type-variable extension**,
    given the type-variable invariant of the extension
    (`TyVarCtx.WellFormed.freshExt`). -/
theorem Env.SimInvariant.tyVarExt {Δ Δ' : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (hΔ : TyVarCtx.FreshExt Δ Δ') (hwfΔ : TyVarCtx.WellFormed D Δ' Γ)
    (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimInvariant D Δ' Γ held Ω where
  core :=
    { wellFormedAndLive :=
        { toWellFormed := h.core.wellFormedAndLive.toWellFormed.tyVarExt hΔ hwfΔ
          allLive := h.core.wellFormedAndLive.allLive }
      anonDroppable := fun hb ha => (h.core.anonDroppable hb ha).tyVarExt hΔ
      outerFrozen := h.core.outerFrozen }
  closedCycles := h.closedCycles
  borrowDepAcyclic := h.borrowDepAcyclic

end BorrowCheck.LLBCA

end
