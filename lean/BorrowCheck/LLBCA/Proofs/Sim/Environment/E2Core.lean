module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.BC.Proofs.EndableFolded
public import BorrowCheck.BC.Proofs.WeakenExceptLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.BC.Proofs.SubtypeInvNodes
public import BorrowCheck.BC.Proofs.DeadRightAlongF

@[expose] public section

/-! # `dead_forms` is derived (R27.30 §1)

`reports/bc3-hcs-design-v17.md` R27.30 §1. The state-local derivation of `dead_forms`
(`Env.DeadForms.of_stateLocal`, R27.27 §1b) and everything it uses that used to live in modules
importing the producers of `Env.SimInvariant` (`AnonForms`, `FksDeadSources`, `DeadFormsImage`,
`MirrorTransferNl`, `PinnedFormSteps`, `E2StateLocal`, and one lemma each from `WfCtxP3`,
`HeaderForms`, `KitValue`, `FormTransfer`, `ForgetMBValues`, `EndLifetimes/Preservation/Preserve`),
moved unchanged (same names) so that this module sits just above `Invariant.lean` and below every
producer. `Env.SimInvariant.deadForms` (end of file) states `dead_forms` of a simulation state,
which is no field of `Env.SimInvariant` (`doc/Proofs/llbca.typ`, § Self-referential values: derived
from the other conjuncts). Its open residue is `Env.imageResidue_TODO`. -/

/-! ## From `WfCtxP3.lean` -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **I8** (same environment). `Env.hctx` is monotone in the context, when the hidden lifetimes
    are live in neither (twin: `Env.hctx_le` with `BC.Ctx.Le.extend_nil_mono` and the anchor pairs
    kept). -/
theorem Env.hctx_le_mono {Γ Γ' : LftCtx} {Ω : Env} (h : BC.Ctx.Le Γ Γ')
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hX' : ∀ x ∈ Ω.hidden, x ∉ Γ'.live) :
    BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω) := by
  exact Env.hctx_le (BC.Ctx.Le.extend_nil_mono h hX hX') fun _ _ hp _ => .inl hp

end BorrowCheck.LLBCA

/-! ## From `HeaderForms.lean` -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `Env.hctx Γ Ω` weakens `Γ` except on the hidden lifetimes: it keeps the stored constraints, and
    kills every lifetime that is neither live in `Γ` nor hidden. -/
theorem Env.hctx_leExcept_hidden (Γ : LftCtx) (Ω : Env) :
    BC.Ctx.LeExcept Ω.hidden.toFinset Γ (Env.hctx Γ Ω) := by
  refine ⟨fun c hc => BC.LftLe.assum (α := c.shorter) (Finset.mem_union_left _ hc), ?_⟩
  intro x hx hl
  refine .dead rfl fun hm => ?_
  rcases Finset.mem_union.mp hm with hm | hm
  · exact hl hm
  · exact hx hm

end BorrowCheck.LLBCA

/-! ## From `KitValue.lean` -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem EnvRead.iff_bindings {Ω : Env} {π : Path} {u : Value} :
    EnvRead Ω π u ↔ ∃ b v, Ω.bindings[π.pos]? = some (b, v) ∧ Read v π.projs u := by
  constructor
  · intro h
    cases h with
    | base hl hrd =>
        obtain ⟨⟨b, r⟩, hp, hr⟩ := Option.map_eq_some_iff.mp hl
        change r = _ at hr
        subst hr
        exact ⟨b, _, hp, hrd⟩
  · rintro ⟨b, v, hb, hrd⟩
    exact .base (by simp [Env.lookup, hb]) hrd

end BorrowCheck.LLBCA

/-! ## From `Preserve.lean` -/

namespace BorrowCheck.LLBCA


theorem Forgettable.mutBorrow_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.mutBorrow ℓ β₀ β τ_p_0 τ_p v)) :
    BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ v.toBC τ_p ∧
      Forgettable D Δ Γ ∅ true v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | mutBorrow htarget hsub hinner =>
      injection htarget with _ _ hβ _ hp hv
      subst hβ
      subst hp
      subst hv
      exact ⟨hsub, hinner.change_alpha_inside⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

end BorrowCheck.LLBCA

/-! ## From `FormTransfer.lean` -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **`Env.hctx_le_of_le`** (R27.22 §4.2 (b)): a weakening `Γ ≤ Γ'` lifts to the hidden
    extensions, when the hidden lifetimes are not live in `Γ` (`hidden_wf`). Generalises
    `Env.hctx_le_hctx_killSet` (`Γ' = Γ.kill Α`). -/
theorem Env.hctx_le_of_le {Γ Γ' : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hle : BC.Ctx.Le Γ Γ') : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω) :=
  Env.hctx_le_mono hle hhw.not_live
    (fun z hz hl => hhw.not_live z hz (BC.Ctx.Le.mem_live_of_live hle hl))

/-- A form in `Γ^Ω` transfers to `Γ'^Ω` for every weakening `Γ'` of `Γ`. -/
theorem HasType.hctx_of_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {w : Value} {τ : BC.Ty} (hhw : Env.HiddenWf Γ Ω)
    (hle : BC.Ctx.Le Γ Γ') (h : HasType D Δ (Env.hctx Γ Ω) Α w τ) :
    HasType D Δ (Env.hctx Γ' Ω) Α w τ :=
  HasType.mono (Env.hctx_le_of_le hhw hle) h

end BorrowCheck.LLBCA

/-! ## From `ForgetMBValues.lean` -/

namespace BorrowCheck.LLBCA


/-- Forgettability of an ADT value: the premises of Forgettable-Adt. -/
theorem Forgettable.inv_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (h : Forgettable D Δ Γ Α inside (.adt T n cons αs? τs vs ηs ζ φ)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ (cons = true ↔ αs? = none) ∧
      T_d.typeVars.length = τs.length ∧ n < T_d.constructors.length ∧
      vs.length = (T_d.ctor n).fields.length ∧
      (cons = false ∧ φ = false →
        ∃ αs θ₀, αs? = some (αs, θ₀) ∧ T_d.lifetimes.length = αs.length ∧
          BC.Forgettable D Δ.toBC Γ Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs)) ∧
      ∀ k (hk : k < vs.length), Forgettable D Δ (Γ.extend ηs
        (ζ.toList.flatMap fun ζ => ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)))
        Α inside vs[k] := by
  cases h with
  | adt htarget hd hshape hlenτ hn hlenvs hclause hΓh hfields =>
      injection htarget with hT hn' hc ha hτ hvs hη hζ hφ
      subst hT hn' hc ha hτ hvs hη hζ hφ hΓh
      exact ⟨_, hd, hshape, hlenτ, hn, hlenvs, hclause, hfields⟩
  | _ => contradiction

end BorrowCheck.LLBCA

/-! ## From `AnonForms.lean` -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- One step below a forgettable, anchor-closed value, at any child but a type-variable payload,
    including the fields of an anchored (`φ = true`) fold. -/
theorem Forgettable.anonStep {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v c : Value} {e : PathElem} {Α' : BC.LftSet} {a : Bool}
    (hf : Forgettable D Δ K Α inside v) (hwf : v.WellFormed D Δ K Α' a)
    (hlive : ∀ η ∈ v.hidden, η ∈ K.live) (hanc : v.AnchorClosed K)
    (hc : v.childAt e = some c) (hnv : e ≠ .var) :
    ∃ Α'' inside', Forgettable D Δ K Α'' inside' c := by
  cases hfc : v.forgetChildAt e with
  | some d =>
      obtain rfl : d = c :=
        Option.some.inj ((Value.childAt_of_forgetChildAt hfc).symm.trans hc)
      exact hf.forgetChild hfc hwf hlive
  | none =>
      rcases Value.forgetBlocked_cases' hc hfc with ⟨name, rfl⟩ |
          ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl⟩ |
          ⟨ℓ, α₀, β_c, τ_p_0, τ_p, τ_c, rfl, rfl⟩ |
          ⟨ℓ, Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, rfl, rfl⟩
      · cases e with
        | var => exact absurd rfl hnv
        | _ => simp [Value.childAt] at hc
      · cases e with
        | field k =>
          simp only [Value.childAt] at hc
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          obtain ⟨_, _, _, _, _, _, _, hfields⟩ := Forgettable.inv_adt hf
          have hηs : ∀ η ∈ ηs, η ∈ K.live := fun η hη => hlive η (by simp [Value.hidden, hη])
          have h := hfields k hk
          rw [hanc.extend_eq hηs] at h
          exact ⟨_, _, h⟩
        | _ => simp [Value.childAt] at hc
      · exact ⟨∅, true, hf.pinnedMutBorrow_content⟩
      · exact ⟨∅, true, hf.cyclicMutBorrow_content⟩

/-- Descent of forgettability along any path avoiding type-variable payloads. -/
theorem Forgettable.anonDescend {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    (hD : D.WellFormed) :
    ∀ {P : PathElems} {v y : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ K Α inside v → v.WellFormed D Δ K Α' a →
    (∀ η ∈ v.hidden, η ∈ K.live) → v.AnchorClosed K → (∀ e ∈ P, e ≠ .var) →
    Read v P y → ∃ Α'' inside', Forgettable D Δ K Α'' inside' y
  | [], v, y, Α, _, inside, _, hf, _, _, _, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨Α, inside, hf⟩
  | e :: P, v, y, Α, Α', inside, a, hf, hwf, hlive, hanc, hnv, hr => by
      obtain ⟨c, hc, hcy⟩ := Read.cons_iff.mp hr
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      obtain ⟨Α₁, i₁, hfc⟩ := Forgettable.anonStep hf hwf hlive hanc hc (hnv e (by simp))
      exact Forgettable.anonDescend hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) (hanc.read hr1)
        (fun e' he' => hnv e' (by simp [he'])) hcy

/-- A plain dead mutable borrow is not frozen. -/
theorem Value.not_frozen_deadMutBorrow {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ¬ (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).Frozen Γ := by
  simp [Value.Frozen, BC.LftFrozenOpt]

/-- `var_frozen` keeps the type-variable payloads off the path of a plain dead mutable borrow. -/
theorem Env.VarPayloadsFrozen.deadMB_varFree {Γ : LftCtx} {Ω : Env}
    (hvf : Env.VarPayloadsFrozen Γ Ω) {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read root P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) : ∀ e ∈ P, e ≠ .var := by
  have hnv := Read.frozen_var_ancestor (Γ := Γ) hr
    (fun _ _ _ hq => hvf (b, root) hm hq) Value.not_frozen_deadMutBorrow
  intro e he hev
  subst hev
  exact hnv he

end BorrowCheck.LLBCA

/-! ## From `FksDeadSources.lean` -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The only child of `⊥(some v)` is `v`. -/
theorem Value.childAt_botSome_eq {v c : Value} {τ : BC.Ty} {e : PathElem}
    (hc : (Value.bot (some v) τ).childAt e = some c) : c = v := by
  match e, hc with
  | .bot, hc => exact (Option.some.inj hc).symm
  | .deref, hc | .loan, hc | .var, hc | .cycle, hc | .field _, hc | .ifThenElse, hc => nomatch hc

/-- `⊥(none)` has no child. -/
theorem Value.childAt_botNone {c : Value} {τ : BC.Ty} {e : PathElem}
    (hc : (Value.bot none τ).childAt e = some c) : False := by
  match e, hc with
  | .bot, hc | .deref, hc | .loan, hc | .var, hc | .cycle, hc | .field _, hc
  | .ifThenElse, hc => nomatch hc

/-- The only child of a cyclic reserved loan is its content. -/
theorem Value.childAt_cyclicResLoan_eq {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v c : Value}
    {e : PathElem} (hc : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).childAt e = some c) :
    c = v := by
  match e, hc with
  | .loan, hc => exact (Option.some.inj hc).symm
  | .bot, hc | .deref, hc | .var, hc | .cycle, hc | .field _, hc | .ifThenElse, hc => nomatch hc

/-- The only child of a virtual mutable loan is its content. -/
theorem Value.childAt_virtualMutLoan_eq {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v c : Value} {e : PathElem} (hc : (Value.virtualMutLoan α₀ α v τ_f τs).childAt e = some c) :
    c = v := by
  match e, hc with
  | .loan, hc => exact (Option.some.inj hc).symm
  | .bot, hc | .deref, hc | .var, hc | .cycle, hc | .field _, hc | .ifThenElse, hc => nomatch hc

/-- The only child of a reserved loan is its content. -/
theorem Value.childAt_resLoan_eq {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v c : Value} {e : PathElem}
    (hc : (Value.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs).childAt e = some c) : c = v := by
  match e, hc with
  | .loan, hc => exact (Option.some.inj hc).symm
  | .bot, hc | .deref, hc | .var, hc | .cycle, hc | .field _, hc | .ifThenElse, hc => nomatch hc

/-- The content of a `⊥(some …)`, a VML, a non-reserved RL or a CRL is forgettable, by the tie of
    `Value.WellFormed` (`⊥`: `Forgettable … false`; the others: `Forgettable ∅ true`). -/
theorem Value.WellFormed.tiedContent_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c : Value} {e : PathElem}
    (hwf : u.WellFormed D Δ K Α ad)
    (hshape : (∃ v τ, u = .bot (some v) τ) ∨
      (∃ α₀ α v τ_f τs, u = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ ℓ α₀ α τ_p v vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs v, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c v, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v)) ∨
      (∃ α τ₀ τ v, u = .deadShrBorrow α τ₀ τ (some v)))
    (hc : u.childAt e = some c) :
    ∃ Α' inside, Forgettable D Δ K Α' inside c := by
  rcases hshape with ⟨v, τ, rfl⟩ | ⟨α₀, α, v, τ_f, τs, rfl⟩ |
      ⟨ℓ, α₀, α, τ_p, v, vis, β₀, β, τ_f, τs, rfl⟩ | ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, v, rfl⟩ |
      ⟨α, a, b, c₀, d, v, rfl⟩ | ⟨α, a, b, v, rfl⟩
  · obtain rfl := Value.childAt_botSome_eq hc
    exact ⟨Α, false, hwf.1⟩
  · obtain rfl := Value.childAt_virtualMutLoan_eq hc
    exact ⟨∅, true, hwf.2.2.2.2.1⟩
  · obtain rfl := Value.childAt_resLoan_eq hc
    exact ⟨∅, true, (hwf.2.2.2.2.2.2.2.1 rfl).2.2⟩
  · obtain rfl := Value.childAt_cyclicResLoan_eq hc
    exact ⟨∅, true, hwf.2.2.2.2.1⟩
  · have hcv : c = v := by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | _ => simp [Value.childAt] at hc
    subst hcv
    exact ⟨Α, false, hwf.2.2.2.2.2.2.2.1⟩
  · have hcv : c = v := by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | _ => simp [Value.childAt] at hc
    subst hcv
    exact ⟨Α, false, hwf.2.2.2.2.1⟩

/-- **Value level of `wfForgettableDeadForm`**: below a well-formed, hidden-live, anchor-closed
    `⊥(some …)`/VML/RL(false)/CRL, a dead plain mutable borrow reached from the content along a
    path entering no type-variable payload has its form. -/
theorem Value.tiedContent_deadForm {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx}
    (hD : D.WellFormed) {Α : BC.LftSet} {ad : Bool} {u c : Value} {e : PathElem}
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwf : u.WellFormed D Δ K Α ad) (hlive : ∀ η ∈ u.hidden, η ∈ K.live)
    (hanc : u.AnchorClosed K)
    (hshape : (∃ v τ, u = .bot (some v) τ) ∨
      (∃ α₀ α v τ_f τs, u = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ ℓ α₀ α τ_p v vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs v, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c v, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v)) ∨
      (∃ α τ₀ τ v, u = .deadShrBorrow α τ₀ τ (some v)))
    (hc : u.childAt e = some c) (hnv : ∀ e' ∈ P, e' ≠ .var)
    (hr : Read c P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ K ∅ w τ_p := by
  have hr1 : Read u [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  obtain ⟨Α', i', hf⟩ := hwf.tiedContent_forgettable hshape hc
  obtain ⟨_, _, hmb⟩ := Forgettable.anonDescend hD hf (hwf.read_at hr1)
    (fun η hη => hlive η (hr1.hidden_subset η hη)) (hanc.read hr1) hnv hr
  exact (Forgettable.mutBorrow_inv hmb).1

/-- **`Env.wfForgettableDeadForm`** (R27.23 §5 item 5): in a well-formed environment, a dead
    plain mutable borrow read at `π = π.pos · (P₁ ++ e :: P₂)`, where `P₁` reads a
    `⊥(some …)`, VML, non-reserved RL or CRL `u` and `P₂` enters no type-variable payload, has
    its form in `Γ^Ω`. -/
theorem Env.wfForgettableDeadForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) {π : Path} {P₁ P₂ : PathElems}
    {e : PathElem} {u : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hπ : π.projs = P₁ ++ e :: P₂) (hu : EnvRead Ω ⟨π.pos, P₁⟩ u)
    (hshape : (∃ v τ, u = .bot (some v) τ) ∨
      (∃ α₀ α v τ_f τs, u = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ ℓ α₀ α τ_p v vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs v, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c v, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v)) ∨
      (∃ α τ₀ τ v, u = .deadShrBorrow α τ₀ τ (some v)))
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hnv : ∀ e' ∈ P₂, e' ≠ .var) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨b', root', hb', hru⟩ := EnvRead.iff_bindings.mp hu
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hm := List.mem_of_getElem? hb
  rw [hπ] at hrd
  obtain ⟨u', hru', hrest⟩ := Read.split hrd
  obtain rfl := Read.det hru hru'
  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
  have hD := hwf.declsWf
  exact Value.tiedContent_deadForm hD ((hwf.bindingsWf _ hm).read_at hru)
    (fun η hη => by
      rw [Env.hctx_live_mem_iff]
      exact .inr (List.mem_flatMap.mpr ⟨_, hm, hru.hidden_subset η hη⟩))
    ((Env.anchorClosed_of_mem hm).read hru) hshape hc hnv hrc

/-- `Env.wfForgettableDeadForm` with the type-variable side condition discharged by
    `var_frozen`. -/
theorem Env.wfForgettableDeadForm_varFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_v : LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hvf : Env.VarPayloadsFrozen Γ_v Ω)
    {π : Path} {P₁ P₂ : PathElems} {e : PathElem} {u : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hπ : π.projs = P₁ ++ e :: P₂) (hu : EnvRead Ω ⟨π.pos, P₁⟩ u)
    (hshape : (∃ v τ, u = .bot (some v) τ) ∨
      (∃ α₀ α v τ_f τs, u = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ ℓ α₀ α τ_p v vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs v, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c v, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v)) ∨
      (∃ α τ₀ τ v, u = .deadShrBorrow α τ₀ τ (some v)))
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hnv := hvf.deadMB_varFree (List.mem_of_getElem? hb) hrd
  rw [hπ] at hnv
  exact Env.wfForgettableDeadForm hwf hπ hu hshape hr
    (fun e' he' => hnv e' (List.mem_append_right _ (List.mem_cons_of_mem _ he')))

end BorrowCheck.LLBCA

/-! ## From `DeadFormsImage.lean` -/

namespace BorrowCheck.LLBCA.DeadFormsImage

open BorrowCheck BorrowCheck.LLBCA
open BorrowCheck.BC (LftCtx)

/-- **`endable` reaches the exact image of a visible position** (the descent of `R20Scratch2`'s
    `form_of_endable_visible`): at a BC-visible position (`Value.VisibleAlong`) of a value whose BC
    image is endable in `Γ`, the BC image of the value read there is endable in `Γ` (through borrow
    currents, shared loans of both visibilities, fake loans, reserved loans with `res`, boxes,
    tuples, unfolded constructors and the stored `if` branch). -/
theorem endable_of_visible {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {u : Value} :
    ∀ (Pi : PathElems) (v : Value), BC.Ty.Endable D Δ Γ v.toBC → v.VisibleAlong Pi →
      Read v Pi u → BC.Ty.Endable D Δ Γ u.toBC
  | [], v, he, _, hr => by
      cases hr with
      | base _ hv =>
          subst hv
          exact he
      | _ => simp_all
  | e :: Pi, v, he, hvis, hr => by
      cases hr with
      | base hp _ => cases hp
      | derefMutBorrow hv hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [Value.toBC] at he
          simp only [Value.VisibleAlong] at hvis
          cases he with
          | mutBorrow hv _ hc =>
              simp only [BC.Ty.mutBorrow.injEq] at hv
              obtain ⟨-, -, rfl⟩ := hv
              exact endable_of_visible _ _ hc hvis hr'
          | _ => simp_all
      | fakeMutLoan hv hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [Value.toBC] at he
          simp only [Value.VisibleAlong] at hvis
          cases he with
          | mutLoan hv hc =>
              simp only [BC.Ty.mutLoan.injEq] at hv
              obtain ⟨-, rfl⟩ := hv
              exact endable_of_visible _ _ hc hvis hr'
          | _ => simp_all
      | @shrLoan _ _ _ vis _ _ _ _ hv hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [Value.VisibleAlong] at hvis
          cases vis with
          | true =>
              simp only [Value.toBC] at he
              cases he with
              | shrLoan hv hc =>
                  simp only [BC.Ty.shrLoan.injEq] at hv
                  obtain ⟨-, rfl⟩ := hv
                  exact endable_of_visible _ _ hc hvis hr'
              | _ => simp_all
          | false =>
              simp only [Value.toBC] at he
              exact endable_of_visible _ _ he hvis hr'
      | @resLoan _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases res with
          | true =>
              simp only [Value.VisibleAlong] at hvis
              simp only [Value.toBC] at he
              cases he with
              | resLoan hv hc _ _ =>
                  simp only [BC.Ty.resLoan.injEq] at hv
                  obtain ⟨-, -, rfl, -, -⟩ := hv
                  exact endable_of_visible _ _ hc hvis hr'
              | _ => simp_all
          | false => simp [Value.VisibleAlong] at hvis
      | derefBox hv hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [Value.toBC] at he
          simp only [Value.VisibleAlong] at hvis
          cases he with
          | box hv hc =>
              simp only [BC.Ty.box.injEq] at hv
              subst hv
              exact endable_of_visible _ _ hc hvis hr'
          | _ => simp_all
      | @fieldTuple _ _ v_i vs i _ _ hv hi hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [Value.VisibleAlong] at hvis
          obtain ⟨v', hv', hvis'⟩ := hvis
          rw [hi] at hv'
          cases hv'
          simp only [Value.toBC] at he
          cases he with
          | tuple hv hc =>
              simp only [BC.Ty.tuple.injEq] at hv
              subst hv
              obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
              have := hc i (by simpa using hlt)
              simp only [List.getElem_map, heq] at this
              exact endable_of_visible _ _ this hvis' hr'
          | _ => simp_all
      | @fieldAdt _ _ υ_f T n cons αs? τs υs ηs ζ φ f _ _ hv hi hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases cons with
          | true =>
              simp only [Value.VisibleAlong] at hvis
              obtain ⟨v', hv', hvis'⟩ := hvis
              rw [hi] at hv'
              cases hv'
              simp only [Value.toBC] at he
              cases he with
              | cons hv hc =>
                  simp only [BC.Ty.cons.injEq] at hv
                  obtain ⟨-, -, -, rfl⟩ := hv
                  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
                  have := hc f (by simpa using hlt)
                  simp only [List.getElem_map, heq] at this
                  exact endable_of_visible _ _ this hvis' hr'
              | _ => simp_all
          | false => simp [Value.VisibleAlong] at hvis
      | @ifThenElse _ _ _ s b _ _ _ _ hv hp hr' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [Value.VisibleAlong] at hvis
          simp only [Value.toBC] at he
          cases b with
          | true =>
              cases he with
              | ifThenElse hv h0 _ =>
                  simp only [if_true, BC.Ty.ifThenElse.injEq] at hv
                  obtain ⟨-, rfl, -⟩ := hv
                  exact endable_of_visible _ _ h0 hvis hr'
              | _ => simp_all
          | false =>
              cases he with
              | ifThenElse hv _ h1 =>
                  simp only [Bool.false_eq_true, if_false, BC.Ty.ifThenElse.injEq] at hv
                  obtain ⟨-, -, rfl⟩ := hv
                  exact endable_of_visible _ _ h1 hvis hr'
              | _ => simp_all
      | var hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | cyclicMutBorrow hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | pinnedMutBorrow hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | virtualMutLoan hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | bot hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | deadMutBorrow hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | deadShrBorrow hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | activatedResBorrow hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | activatedResLoan hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis
      | cyclicResLoan hv hp _ => subst hv; simp [Value.VisibleAlong] at hvis

/-- **Image lemma, exact positions** (`R20Scratch2` [K]). At a BC-visible position of a value whose
    BC image is endable in `Γ`, a dead plain mutable borrow has its form in `Γ`: `endable` reaches
    its exact image (`endable_of_visible`), whose dead clause is the form. -/
theorem form_of_endable_visible {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (Pi : PathElems) (v : Value)
    (he : BC.Ty.Endable D Δ Γ v.toBC) (hvis : v.VisibleAlong Pi)
    (hr : Read v Pi (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) : BC.Subtype D Δ Γ ∅ w.toBC τ_p := by
  have hu := endable_of_visible Pi v he hvis hr
  simp only [Value.toBC] at hu
  exact (BC.Ty.Endable_mutBorrow (α := none)).mp hu |>.1 (.emptyDead rfl)

/-- A named binding of the current frame is a binding of BC's view. -/
theorem mem_toBC_of_named_cur {Ω : Env} {π : Path} {x : String} {u : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, u)) (hcur : ¬ Ω.OutsideCurFrame π) :
    (x, u.toBC) ∈ Ω.toBC.bindings := by
  have hlt : π.pos < Ω.curFrame.bindings.length := Nat.lt_of_not_le hcur
  have hc := Env.curFrame_bindings_getElem? hlt
  rw [hb] at hc
  exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hc, rfl⟩

/-- The residue of a mirror: the stored type leaves the structural heads, at a node that is not a
    `⊥`, along a prefix of the subject's path (a loan, an ADT header, …). -/
def MirrorResidue (τ : BC.Ty) (Q : BC.PathElems) : Prop :=
  ∃ Q₁ Q₂ τ₁, Q = Q₁ ++ Q₂ ∧ BC.Ty.StructAt τ Q₁ τ₁ ∧ ¬ τ₁.StructHead ∧ ∀ τ_b, τ₁ ≠ .bot τ_b

/-- How a mirror moves from the endability context `Γ₂` to the tie context `Γ₁`: dead lifetimes of
    `Γ₁` are dead in `Γ₂`, and the give-back obligations `C ≤ P` that `endable` checks at the
    mutable-borrow types of the stored type `τ` hold in `Γ₁`. Trivial when `Γ₁ = Γ₂`
    (`MirrorTransfer.self`); in the hidden extension, the `hCP` lift (`MirrorTransfer.hctx`). -/
def MirrorTransfer (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₁ Γ₂ : LftCtx) (τ : BC.Ty) : Prop :=
  (∀ a, BC.LftDead Γ₁ a → BC.LftDead Γ₂ a) ∧
    ∀ Q β P C, BC.Ty.StructAt τ Q (.mutBorrow (BC.LftVar.ofOpt β) P C) →
      BC.Subtype D Δ Γ₂ ∅ C P → BC.Subtype D Δ Γ₁ ∅ C P

/-- Inversion at the image node of a mirror: the mirror node `τu` of `&∅ mut (P₀ | C₀)` is a dead
    mutable-borrow type whose header is good (`hgood`), a `⊥` (Subtype-Bot, whose `Forgettable`
    gives the kill-step), or a residue. -/
theorem mirror_node {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ τu : BC.Ty} {Q : BC.PathElems} {P₀ C₀ : BC.Ty} (hD : D.WellFormed)
    (hw : (BC.Ty.mutBorrow none P₀ C₀).WellFormed D Δ)
    (hst : BC.Ty.StructAt τ Q τu)
    (hgood : ∀ β P C, τu = .mutBorrow (BC.LftVar.ofOpt β) P C → BC.LftDead Γ β →
      BC.Subtype D Δ Γ ∅ C P)
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow none P₀ C₀) τu) :
    BC.Subtype D Δ Γ ∅ C₀ P₀ ∨ MirrorResidue τ Q := by
  cases h with
  | refl he =>
      exact .inl (hgood none P₀ C₀ he.symm (.emptyDead rfl))
  | @mutBorrow _ _ _ _ α β _ P _ C h0 h1 hge hp hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0
      obtain ⟨hα, rfl, rfl⟩ := h0
      have hα' := congrArg BC.LftVar.toFree? hα
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'
      subst hα'
      have hβ : BC.LftDead Γ β := BC.LftDead.leDead (.emptyDead rfl) hge
      rw [BC.LftVar.monadLift_eq_ofOpt] at h1
      have hCP := hgood β P C h1 hβ
      have hcC : BC.Subtype D Δ Γ ∅ C₀ C :=
        hc.toSubtype.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe (.emptyDead rfl) h)
      exact .inl (BC.Subtype.trans hcC (BC.Subtype.trans hCP hp.toSubtype))
  | bot h0 h1 hf _ _ =>
      subst h0
      have := BC.Forgettable.structAt_kill hD .nil rfl hw hf
      exact .inl (by simpa [BC.LftVar.toFree?, BC.LftCtx.killOpt] using this)
  | mutBorrowDeadRight _ _ hf _ _ | shrBorrowDeadRight _ _ hf _ =>
      have := BC.Forgettable.structAt_kill hD .nil rfl hw hf
      exact .inl (by simpa [BC.LftVar.toFree?, BC.LftCtx.killOpt] using this)
  | _ =>
      first
        | (exfalso; simp_all; done)
        | exact .inr ⟨Q, [], _, by simp, hst, by simp_all [BC.Ty.StructHead], by simp_all⟩

/-- The third outcome of `BC.SubtypeTF.structPath_inv` (`BC.SubtypeTF.DeadRightAlong`: a mutable
    borrow `&α mut (τ_p | τ_c)` crossed by the path is related to the target's only by
    Subtype-MutableBorrow-Dead-Right) carries the `Forgettable` premise of that Dead-Right step
    (`BC.SubtypeTF.DeadRightAlong.toF`). -/
theorem DeadRightAlong.forgettable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {Q : BC.PathElems} (hwf : σ.WellFormed D Δ)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q) (hTF : BC.SubtypeTF D Δ Γ Α σ τ) :
    ∃ (Q₁ Q₂ : BC.PathElems) (α : Option BC.LftVar) (τ_p τ_c : BC.Ty) (Α' : BC.LftSet),
      Q = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt σ Q₁ (.mutBorrow α τ_p τ_c) ∧
      BC.Forgettable D Δ Γ Α' false (.mutBorrow α τ_p τ_c) := by
  obtain ⟨Q₁, Q₂, α, -, τ_p, τ_c, -, -, hQ, hσ₁, -, -, hf, -⟩ :=
    BC.SubtypeTF.DeadRightAlong.toF hwf hTF hdr
  exact ⟨Q₁, Q₂, _, τ_p, τ_c, _, hQ, hσ₁, hf⟩

/-- The mirror (`form_of_mirror_gen`) at the third outcome of `BC.SubtypeTF.structPath_inv`: the
    crossed borrow is forgettable (`DeadRightAlong.forgettable`), and its forgettability read
    down to the image gives the form. -/
theorem form_of_mirror_deadRightAlong {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {Q₀ Q : BC.PathElems} {P₀ C₀ : BC.Ty} (hD : D.WellFormed)
    (hwσ : σ.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ Α σ τ)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q₀)
    (hpre : ∃ Q₂, Q = Q₀ ++ Q₂) (hst : BC.Ty.StructAt σ Q (.mutBorrow none P₀ C₀)) :
    BC.Subtype D Δ Γ ∅ C₀ P₀ := by
  obtain ⟨Q₁, Q₂, α, τ_p, τ_c, Α', rfl, hσ₁, hf⟩ := DeadRightAlong.forgettable hwσ hdr hTF
  obtain ⟨Q₃, rfl⟩ := hpre
  rw [List.append_assoc] at hst
  obtain ⟨N, hN, hNu⟩ := BC.Ty.StructAt.split_arlShapes hst
  cases hN.det hσ₁
  have := BC.Forgettable.structAt_kill hD hNu rfl (hσ₁.wellFormed hwσ) hf
  simpa [BC.LftVar.toFree?, BC.LftCtx.killOpt] using this

/-- **The mirror lemma, generic form.** Let `σ ≤ τ` (trans-free) and let `σ` read the image
    `&∅ mut (P₀ | C₀)` of a dead plain mutable borrow along a structural path `Q`. If the dead
    mutable-borrow type that `τ` reads along `Q` (if any) has a good header (`hgood`), then
    `Γ ⊢ C₀ ≤ P₀`, unless `τ` leaves the structural heads at a non-`⊥` node along `Q`
    (`MirrorResidue`). A `⊥` at or above the image gives the form through Subtype-Bot's
    `Forgettable`, read down to the borrow (`BC.Forgettable.structAt_kill`). -/
theorem form_of_mirror_gen {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {σ τ : BC.Ty} {Q : BC.PathElems} {P₀ C₀ : BC.Ty} (hD : D.WellFormed)
    (hwσ : σ.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ Α σ τ)
    (hgood : ∀ β P C, BC.Ty.StructAt τ Q (.mutBorrow (BC.LftVar.ofOpt β) P C) →
      BC.LftDead Γ β → BC.Subtype D Δ Γ ∅ C P)
    (hst : BC.Ty.StructAt σ Q (.mutBorrow none P₀ C₀)) :
    BC.Subtype D Δ Γ ∅ C₀ P₀ ∨ MirrorResidue τ Q := by
  have hw := hst.wellFormed hwσ
  rcases BC.SubtypeTF.structPath_inv hst hwσ hTF with
    ⟨τu, hstτ, hsub, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
  · exact mirror_node hD hw hstτ (fun β P C he hβ => hgood β P C (he ▸ hstτ) hβ) hsub
  · by_cases hb : ∃ τ_b, τ₁ = .bot τ_b
    · obtain ⟨τ_b, rfl⟩ := hb
      subst hQ
      obtain ⟨σ₁, hσ₁, hσ₁'⟩ := BC.Ty.StructAt.split_arlShapes hst
      have hhead : σ₁.StructHead := hσ₁'.structHead trivial
      rcases BC.SubtypeTF.structPath_inv hσ₁ hwσ hTF with
        ⟨τu, hstτ, hsub, -⟩ | ⟨Q₁', e', Q₂', τ₁', hQ', hst₁', hn'⟩ | hdr
      · cases hstτ.det hst₁
        cases hsub with
        | bot h0 h1 hf _ _ =>
            subst h0
            have := BC.Forgettable.structAt_kill hD hσ₁' rfl (hσ₁.wellFormed hwσ) hf
            exact .inl (by simpa [BC.LftVar.toFree?, BC.LftCtx.killOpt] using this)
        | _ => exfalso; simp_all [BC.Ty.StructHead]
      · subst hQ'
        exact absurd (BC.Ty.StructAt.prefix_structHead hst₁ hst₁') hn'
      · exact .inl (form_of_mirror_deadRightAlong hD hwσ hTF hdr ⟨_, rfl⟩ hst)
    · exact .inr ⟨Q₁, e :: Q₂, τ₁, hQ, hst₁, hn, fun τ_b h => hb ⟨τ_b, h⟩⟩
  · exact .inl (form_of_mirror_deadRightAlong hD hwσ hTF hdr ⟨[], by simp⟩ hst)

/-- **The mirror lemma** (R27.20 §"image lemma"; the mirror cases of R27.23 §4.1). Let `σ ≤ τ`
    (trans-free) in the tie context `Γ₁`, with `τ` endable in `Γ₂` (`MirrorTransfer`), and let `σ`
    read the image `&∅ mut (P₀ | C₀)` of a dead plain mutable borrow along a structural path `Q`.
    Then `Γ₁ ⊢ C₀ ≤ P₀`, unless `τ` leaves the structural heads at a non-`⊥` node along `Q`
    (`MirrorResidue`): `τ` reads a dead mutable-borrow type there (Subtype-MutableBorrow inversion,
    Endable-MutableBorrow's dead clause), or a `⊥` at or above it. -/
theorem form_of_mirror {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : LftCtx} {Α : BC.LftSet}
    {σ τ : BC.Ty} {Q : BC.PathElems} {P₀ C₀ : BC.Ty} (hD : D.WellFormed)
    (hwσ : σ.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ₁ Α σ τ) (hend : τ.Endable D Δ Γ₂)
    (htr : MirrorTransfer D Δ Γ₁ Γ₂ τ)
    (hst : BC.Ty.StructAt σ Q (.mutBorrow none P₀ C₀)) :
    BC.Subtype D Δ Γ₁ ∅ C₀ P₀ ∨ MirrorResidue τ Q :=
  form_of_mirror_gen hD hwσ hTF
    (fun β P C hstτ hβ => htr.2 Q β P C hstτ
      (BC.Ty.Endable.structAt_dead hstτ rfl hend (htr.1 β hβ))) hst

/-! ### The activated reserved loan's content (round 19) -/

/-- A type read structurally down to a mutable-borrow type has a structural head (box, tuple,
    constructor application or mutable borrow), never a loan. -/
theorem structAt_mutBorrow_head {σ m : BC.Ty} {R : BC.PathElems} (h : BC.Ty.StructAt σ R m)
    {β : Option BC.LftVar} {p c : BC.Ty} (hm : m = .mutBorrow β p c) :
    (∃ τ, σ = .box τ) ∨ (∃ τs, σ = .tuple τs) ∨ (∃ T n τs υs, σ = .cons T n τs υs) ∨
      ∃ β' p' c', σ = .mutBorrow β' p' c' := by
  cases h with
  | nil => exact .inr (.inr (.inr ⟨β, p, c, hm⟩))
  | box _ => exact .inl ⟨_, rfl⟩
  | tuple _ _ => exact .inr (.inl ⟨_, rfl⟩)
  | cons _ _ => exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  | mutBorrow _ => exact .inr (.inr (.inr ⟨_, _, _, rfl⟩))

/-- A future type of a reserved loan headed by a loan or a reserved borrow (the re-check of the
    content through Subtype-MutableLoan-Right against such a future type: residue). -/
def LoanHeaded (τ : BC.Ty) : Prop :=
  (∃ a t, τ = .mutLoan a t) ∨ (∃ a t, τ = .shrLoan a t) ∨
    (∃ a p c b f, τ = .resLoan a p c b f) ∨ ∃ a p b f, τ = .resBorrow a p b f

/-- The content re-checked against the future type itself (Subtype-MutableLoan-Right): the mirror
    after Subtype-MutableLoan-Dead-Left, the kill-step of `Forgettable` read at the subject after
    Subtype-Bot, or a loan-headed future type. -/
theorem form_of_arlContent_right {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α : BC.LftSet} {u σ τ_f : BC.Ty} {γ : Option BC.LftVar} {R : BC.PathElems}
    {P₀ C₀ : BC.Ty} (hD : D.WellFormed) (hu : u = .mutLoan γ σ)
    (hwu : u.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ₁ Α u τ_f)
    (hend : τ_f.Endable D Δ Γ₂) (htr : MirrorTransfer D Δ Γ₁ Γ₂ τ_f)
    (hst : BC.Ty.StructAt σ R (.mutBorrow none P₀ C₀)) :
    BC.Subtype D Δ Γ₁ ∅ C₀ P₀ ∨ MirrorResidue τ_f R ∨ LoanHeaded τ_f := by
  subst hu
  have hwσ : σ.WellFormed D Δ := (BC.Ty.WellFormed.mutLoan_iff.mp hwu).1
  have hfa : BC.Ty.ForgetAt (.mutLoan γ σ) (.mutBorrow none P₀ C₀) := .mutLoan hst.forgetAt
  cases hTF with
  | refl he => exact .inr (.inr (.inl ⟨_, _, he.symm⟩))
  | mutLoan _ h1 _ _ => exact .inr (.inr (.inl ⟨_, _, h1⟩))
  | mutLoanDeadLeft h0 h1 _ hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      subst h1
      exact (form_of_mirror hD hwσ hsub hend htr hst).imp id .inl
  | mutLoanRightForget _ h1 _ _ => exact .inr (.inr (.inl ⟨_, _, h1⟩))
  | mutLoanRight _ h1 _ => exact .inr (.inr (.inl ⟨_, _, h1⟩))
  | shrLoanRight _ h1 _ => exact .inr (.inr (.inr (.inl ⟨_, _, h1⟩)))
  | resLoanRight h1 _ _ _ _ _ _ => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h1⟩))))
  | resBorrowRight h1 _ _ => exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, h1⟩))))
  | bot h0 h1 hf _ _ =>
      subst h0
      have h := BC.Forgettable.forgetAt_kill hD hfa rfl hwu hf
      simp only [BC.LftVar.toFree?, BC.LftCtx.killOpt] at h
      exact .inl h
  | mutBorrowDeadRight _ _ hf _ _ | shrBorrowDeadRight _ _ hf _ =>
      have h := BC.Forgettable.forgetAt_kill hD hfa rfl hwu hf
      simp only [BC.LftVar.toFree?, BC.LftCtx.killOpt] at h
      exact .inl h
  | _ => exfalso; simp_all

/-- The given-back value re-checked against the reserved loan type itself (after
    Subtype-MutableLoan-Dead-Left): the mirror against the future type (Subtype-MutableLoan-Right),
    or the kill-step of the RightForget `Forgettable` read at the subject. -/
theorem form_of_arlContent_inner {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α : BC.LftSet} {σ τ_f T : BC.Ty} {β : Option BC.LftVar} {R : BC.PathElems}
    {P₀ C₀ : BC.Ty} (hD : D.WellFormed) (hT : T = .mutLoan β τ_f)
    (hwσ : σ.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ₁ Α σ T)
    (hend : τ_f.Endable D Δ Γ₂) (htr : MirrorTransfer D Δ Γ₁ Γ₂ τ_f)
    (hst : BC.Ty.StructAt σ R (.mutBorrow none P₀ C₀)) :
    BC.Subtype D Δ Γ₁ ∅ C₀ P₀ ∨ MirrorResidue τ_f R := by
  subst hT
  have hhead := structAt_mutBorrow_head hst rfl
  have hnl : ∀ a t, σ ≠ .mutLoan a t := by
    intro a t he
    subst he
    rcases hhead with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩
    · cases h
    · cases h
    · cases h
    · cases h
  have hns : ∀ a t, σ ≠ .shrLoan a t := by
    intro a t he
    subst he
    rcases hhead with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩
    · cases h
    · cases h
    · cases h
    · cases h
  have hny : ∀ a l, σ ≠ .symbolic a l := by
    intro a l he
    subst he
    rcases hhead with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩
    · cases h
    · cases h
    · cases h
    · cases h
  cases hTF with
  | refl he => exact absurd he (hnl _ _)
  | mutLoan h0 _ _ _ => exact absurd h0 (hnl _ _)
  | mutLoanDeadLeft h0 _ _ _ => exact absurd h0 (hnl _ _)
  | shrLoanDeadLeft h0 _ _ _ => exact absurd h0 (hns _ _)
  | mutLoanRightForget h0 h1 _ hf =>
      subst h0
      have h := BC.Forgettable.forgetAt_kill hD hst.forgetAt rfl hwσ hf
      simp only [BC.LftVar.toFree?, BC.LftCtx.killOpt] at h
      exact .inl h
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      exact form_of_mirror hD hwσ hsub hend htr hst
  | symbolicLeft h0 _ => exact absurd h0 (hny _ _)
  | _ => exfalso; simp_all

/-- **The activated reserved loan's mirror** (R-IMG-NEST, ARL row; round 19). A dead plain mutable
    borrow read along a structural path `R` of the given-back value `σ` of an activated reserved
    loan, whose content `⌊γ mut σ⌋` is tied to `⌊β mut τ_f⌋` (the WF clause) with the future type
    `τ_f` endable, has its form, by the outcome of the tie:
    * Subtype-MutableLoan (congruence) or Subtype-Refl: the mirror against `τ_f`;
    * Subtype-MutableLoan-RightForget: its `Forgettable` premise, in the tie context itself, read at
      the subject (Forgettable-MutableBorrow at the view `∅`: no kill) — the full form;
    * Subtype-MutableLoan-Dead-Left: `form_of_arlContent_inner`;
    * Subtype-MutableLoan-Right: `form_of_arlContent_right`;
    up to `MirrorResidue τ_f R` (R-IMG-HDR) and a loan- or reserved-borrow-headed `τ_f`. -/
theorem form_of_arlContent {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α : BC.LftSet} {u T σ τ_f : BC.Ty} {γ β : Option BC.LftVar} {R : BC.PathElems}
    {P₀ C₀ : BC.Ty} (hD : D.WellFormed) (hu : u = .mutLoan γ σ) (hT : T = .mutLoan β τ_f)
    (hwu : u.WellFormed D Δ) (hTF : BC.SubtypeTF D Δ Γ₁ Α u T)
    (hend : τ_f.Endable D Δ Γ₂) (htr : MirrorTransfer D Δ Γ₁ Γ₂ τ_f)
    (hst : BC.Ty.StructAt σ R (.mutBorrow none P₀ C₀)) :
    BC.Subtype D Δ Γ₁ ∅ C₀ P₀ ∨ MirrorResidue τ_f R ∨ LoanHeaded τ_f := by
  have hwσ : σ.WellFormed D Δ := (BC.Ty.WellFormed.mutLoan_iff.mp (hu ▸ hwu)).1
  cases hTF with
  | refl he =>
      rw [hu, hT] at he
      simp only [BC.Ty.mutLoan.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact (form_of_mirror hD hwσ (BC.SubtypeTF.refl (Α := ∅) rfl) hend htr hst).imp id .inl
  | mutLoan h0 h1 _ hsub =>
      rw [hu] at h0
      rw [hT] at h1
      simp only [BC.Ty.mutLoan.injEq] at h0 h1
      obtain ⟨-, rfl⟩ := h0
      obtain ⟨-, rfl⟩ := h1
      exact (form_of_mirror hD hwσ hsub hend htr hst).imp id .inl
  | mutLoanDeadLeft h0 h1 _ hsub =>
      rw [hu] at h0
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      exact (form_of_arlContent_inner hD (h1.symm.trans hT) hwσ hsub hend htr hst).imp id .inl
  | mutLoanRightForget h0 _ _ hf =>
      subst h0
      have hfa : BC.Ty.ForgetAt u (.mutBorrow none P₀ C₀) := by
        rw [hu]
        exact .mutLoan hst.forgetAt
      have h := BC.Forgettable.forgetAt_kill hD hfa rfl hwu hf
      simp only [BC.LftVar.toFree?, BC.LftCtx.killOpt] at h
      exact .inl h
  | mutLoanRight h0 h1 hsub =>
      subst h0
      rw [hT] at h1
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      exact form_of_arlContent_right hD hu hwu hsub hend htr hst
  | _ => exfalso; simp_all

end BorrowCheck.LLBCA.DeadFormsImage

/-! ## From `MirrorTransferNl.lean` -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **The `hCP` lift, `lifetimes_nl` form.** If no hidden lifetime of `Ω` is live in `Γ'`, a
    subtyping between closed well-formed types naming no hidden lifetime outside their layout
    annotations holds in `Env.hctx Γ' Ω` (`BC.subtype_leExcept_lifetimes` with `Z = hidden(Ω)`). -/
theorem Env.hCP_lift_nl {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ' : LftCtx}
    {Ω : Env} {Α : BC.LftSet} {C P : BC.Ty}
    (hΓ' : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) (hCw : C.WellFormedL D Δ) (hCc : C.Closed)
    (hPw : P.WellFormedL D Δ) (hPc : P.Closed)
    (hC : ∀ z ∈ Ω.hidden, z ∉ C.lifetimes) (hP : ∀ z ∈ Ω.hidden, z ∉ P.lifetimes)
    (hΑ : ∀ z ∈ Ω.hidden, z ∉ Α.lifetimes)
    (h : BC.Subtype D Δ Γ' Α C P) :
    BC.Subtype D Δ (Env.hctx Γ' Ω) Α C P :=
  BC.subtype_leExcept_lifetimes hD hCw hCc hPw hPc h (Env.hctx_leExcept_hidden Γ' Ω)
    (fun z hz => hΓ' z (List.mem_toFinset.mp hz))
    (fun z hz => hC z (List.mem_toFinset.mp hz))
    (fun z hz => hP z (List.mem_toFinset.mp hz))
    (fun z hz => hΑ z (List.mem_toFinset.mp hz))

/-- **The `hCP` lift as a mirror transfer, `lifetimes_nl` form**: as `MirrorTransfer.hctx`, for a
    well-formed stored type naming no hidden lifetime outside its layout annotations. -/
theorem DeadFormsImage.MirrorTransfer.hctx_nl {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ' : LftCtx} {Ω : Env} {τ : BC.Ty} (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live)
    (hτw : τ.WellFormed D Δ) (hτ : ∀ z ∈ Ω.hidden, z ∉ τ.lifetimes) :
    DeadFormsImage.MirrorTransfer D Δ (Env.hctx Γ' Ω) Γ' τ := by
  refine ⟨fun a ha => ?_, fun Q β P C hst h => ?_⟩
  · cases ha with
    | emptyDead h => exact .emptyDead h
    | dead hα_eq hn => exact .dead hα_eq fun hl => hn (Finset.mem_union_left _ hl)
  · have hsub := hst.lifetimes_subset
    obtain ⟨-, hPw, hCw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (hst.wellFormed hτw)
    refine Env.hCP_lift_nl hD hX hCw.toL (hCw.closed _) hPw.toL (hPw.closed _)
      (fun z hz hm => hτ z hz (hsub ?_)) (fun z hz hm => hτ z hz (hsub ?_))
      (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) h
    · simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hm
    · simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl (.inr hm)

/-! ### The fold mirror at a first blocker (round 18) -/

/-- The visible children of a value whose anchors are hidden have hidden anchors. -/
theorem Value.AnchorsHidden.visibleChildAt {v c : Value} {e : PathElem} (h : v.AnchorsHidden)
    (hc : v.visibleChildAt e = some c) : c.AnchorsHidden := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h i hi
      | _ => simp [Value.visibleChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              exact Values.AnchorsHidden.get h.2 i hi
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              exact h
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          exact h
      | _ => simp [Value.visibleChildAt] at hc
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          exact h
      | _ => simp [Value.visibleChildAt] at hc
  | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          exact h
      | _ => simp [Value.visibleChildAt] at hc
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          exact h
      | _ => simp [Value.visibleChildAt] at hc
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          exact h
      | _ => simp [Value.visibleChildAt] at hc
  | _ => cases e with | _ => simp [Value.visibleChildAt] at hc

/-- Anchors stay hidden along a visible path. -/
theorem Value.AnchorsHidden.read_visible {v y : Value} {Q : PathElems} (h : v.AnchorsHidden)
    (hv : v.VisibleAlong Q) (hr : Read v Q y) : y.AnchorsHidden := by
  induction Q generalizing v with
  | nil =>
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      exact h
  | cons e Q ih =>
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c :=
        Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      exact ih (h.visibleChildAt hc) hcQ hr'

/-- The children of a value whose anchors are hidden have hidden anchors, at every step but the
    `⊥` one (`anchors_hidden` does not descend into a `⊥`'s content). -/
theorem Value.AnchorsHidden.childAt_e2 {v c : Value} {e : PathElem} (h : v.AnchorsHidden)
    (hc : v.childAt e = some c) (hnb : e ≠ .bot) : c.AnchorsHidden := by
  unfold Value.childAt at hc
  split at hc
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => cases hc; exact h
  next => exact absurd rfl hnb
  next => exact absurd rfl hnb
  next => exact absurd rfl hnb
  next => cases hc; exact h
  next vs i =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    exact Values.AnchorsHidden.get h i hi
  next υs f =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    exact Values.AnchorsHidden.get h.2 f hi
  next => cases hc; exact h
  next => cases hc

mutual
/-- Hidden anchors are dead anchors (`anchors_hidden` asks every fold anchor to be `∅`, which is
    dead in every context). -/
theorem Value.AnchorsHidden.anchorsDead_e2 {Γ : LftCtx} :
    ∀ {v : Value}, v.AnchorsHidden → v.AnchorsDead Γ
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .tuple vs, h => Values.AnchorsHidden.anchorsDead_e2 (vs := vs) h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .pinnedMutBorrow _ _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .virtualMutLoan _ _ v _ _, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .fakeMutLoan _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .shrLoan _ _ _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .activatedResLoan _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .box v, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      obtain ⟨rfl, h⟩ := h
      exact ⟨(.emptyDead rfl), Values.AnchorsHidden.anchorsDead_e2 (vs := vs) h⟩
  | .bot _ _, _ => trivial
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h => Value.AnchorsHidden.anchorsDead_e2 (v := v) h

theorem Values.AnchorsHidden.anchorsDead_e2 {Γ : LftCtx} :
    ∀ {vs : List Value}, Values.AnchorsHidden vs → Values.AnchorsDead Γ vs
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.AnchorsHidden.anchorsDead_e2 (v := v) h.1,
        Values.AnchorsHidden.anchorsDead_e2 (vs := vs) h.2⟩
end

/-- **The form below a node whose BC view is forgettable** (R-IMG-PATH `kill`, round 26). In a
    state `Ω` well formed in `Γ`, with valid lifetimes, let `n`, with hidden anchors, be read in a
    binding. If `n`'s BC view is forgettable in `Γ^Ω`, then so is `n` itself
    (`Forgettable.of_toBC_inside_folds`: the hidden lifetimes are live in `Γ^Ω`, and hidden anchors
    are dead, `Value.AnchorsHidden.anchorsDead_e2`), and the forgettability is read down to a dead
    plain mutable borrow below `n` (`Forgettable.anonDescend`): its form in `Γ^Ω`. -/
theorem Env.form_of_bcForgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hall : Env.AllValidLifetimes Γ Ω)
    {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings) {Pn : PathElems} {n : Value}
    (hrn : Read root Pn n) (hanc : n.AnchorsHidden) {Α : BC.LftSet} {inside : Bool}
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside n.toBC) {Q : PathElems}
    (hnv : ∀ e ∈ Q, e ≠ .var) {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read n Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  have hD := hwf.declsWf
  have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
  have hHL : n.HiddenLive (Env.hctx Γ Ω) := fun η hη => by
    rw [Env.hctx_live_mem_iff]
    exact .inr (List.mem_flatMap.mpr ⟨_, hm, hrn.hidden_subset η hη⟩)
  have hfv := Forgettable.of_toBC_inside_folds hD hwn ((hall _ hm).read hrn) rfl
    (hf.mono_inside (fun _ => rfl)) hHL (Value.FoldsOk.of_anchorsDead hanc.anchorsDead_e2 hHL)
  obtain ⟨_, _, hmb⟩ := Forgettable.anonDescend hD hfv hwn hHL
    ((Env.anchorClosed_of_mem hm).read hrn) hnv hr
  exact (Forgettable.mutBorrow_inv hmb).1

/-- **The residue of the fold mirror at a first blocker**: the subject's path in the field is not
    structural (R-IMG-PATH), or the instantiated field type leaves the structural heads along the
    path (R-IMG-HDR, `DeadFormsImage.MirrorResidue`). (A two-state borrow of the declaration at the
    image, R-IMG-2ST, is closed: `adt_twoState_ex`.) -/
def Env.FoldImageResidue (D : BC.DeclCtx) (T : String) (m : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P : PathElems) : Prop :=
  ¬ c.StructAlong P ∨
    ∃ αs θ₀ T_d τf, hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧
      (T_d.fieldTypesExists m αs τs (ηs.map some))[k]? = some τf ∧
      DeadFormsImage.MirrorResidue τf (PathElems.toBCS P)

/-- The coercion of an ADT's lifetime arguments into BC's optional lifetime variables. -/
theorem adt_args_coe (αs : List (Option Lifetime)) :
    (αs >>= fun a => pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      simp only [List.bind_eq_flatMap, List.flatMap_cons, List.pure_def, List.singleton_append,
        List.map_cons, List.cons.injEq] at ih ⊢
      exact ⟨by simp, ih⟩

/-! ### R-IMG-2ST: a dead header of a declared two-state borrow (round 23) -/

/-- A structural path down to a mutable-borrow type of a declared field type reads a nonempty
    lifetime, free lifetimes of which are lifetimes of the field type. -/
theorem structAt_mutBorrow_lft {β_d : Option BC.LftVar} {p c : BC.Ty} :
    ∀ {f : BC.Ty} {R : BC.PathElems}, BC.Ty.StructAt f R (.mutBorrow β_d p c) →
      f.noEmptyLifetime → β_d ≠ none ∧ ∀ a, β_d = some (.free a) → a ∈ f.lifetimes := by
  intro f R h
  generalize hmd : BC.Ty.mutBorrow β_d p c = m at h
  induction h with
  | nil =>
      subst hmd
      intro hne
      simp only [BC.Ty.noEmptyLifetime] at hne
      refine ⟨hne.1, fun a ha => ?_⟩
      subst ha
      simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | box _ ih =>
      intro hne
      simp only [BC.Ty.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hmd hne
      exact ⟨h1, fun a ha => by simpa [BC.Ty.lifetimes] using h2 a ha⟩
  | @tuple τs i τ u P hget _ ih =>
      intro hne
      simp only [BC.Ty.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hmd (hne τ (List.mem_of_getElem? hget))
      refine ⟨h1, fun a ha => ?_⟩
      simp only [BC.Ty.lifetimes]
      exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, h2 a ha⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      intro hne
      simp only [BC.Ty.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hmd (hne.2 υ (List.mem_of_getElem? hget))
      refine ⟨h1, fun a ha => ?_⟩
      simp only [BC.Ty.lifetimes]
      exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr
        (.inr ⟨υ, List.mem_of_getElem? hget, h2 a ha⟩)
  | mutBorrow _ ih =>
      intro hne
      simp only [BC.Ty.noEmptyLifetime] at hne
      obtain ⟨h1, h2⟩ := ih hmd hne.2.2
      refine ⟨h1, fun a ha => ?_⟩
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (h2 a ha)

/-- A structural path through a type variable ends at it. -/
theorem structAt_var_prefix {a : String} :
    ∀ {f : BC.Ty} {R₁ : BC.PathElems}, BC.Ty.StructAt f R₁ (.var a) →
      ∀ {R₂ : BC.PathElems} {m : BC.Ty}, BC.Ty.StructAt f (R₁ ++ R₂) m → m = .var a := by
  intro f R₁ h
  generalize hv : BC.Ty.var a = x at h
  induction h with
  | nil =>
      subst hv
      intro R₂ m hm
      cases hm with
      | nil => rfl
  | box _ ih =>
      intro R₂ m hm
      cases hm with
      | box h => exact ih hv h
  | tuple hget _ ih =>
      intro R₂ m hm
      cases hm with
      | tuple hget' h =>
          rw [hget] at hget'
          cases hget'
          exact ih hv h
  | cons hget _ ih =>
      intro R₂ m hm
      cases hm with
      | cons hget' h =>
          rw [hget] at hget'
          cases hget'
          exact ih hv h
  | mutBorrow _ ih =>
      intro R₂ m hm
      cases hm with
      | mutBorrow h => exact ih hv h

/-- **The folded twin's two-state case, refined** (R-IMG-2ST, round 23,
    `reports/bc3-w2-r23.md`): if the declared field writes a two-state borrow at the image
    (`TypeDecl.TwoStateAt`) of a dead mutable-borrow type `&β mut (P | C)` of an instantiated field
    type, then a lifetime argument is dead (`AdtLftPending`) or `β` is one of the existential
    instantiations `γ⃗`: the declared lifetime is not `∅` (`noEmptyLifetime`) and is bound
    (`TypeDecl.Consistent`), by a parameter (whose argument `β` is then dead) or an existential. -/
theorem adt_twoState_ex {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {n : Nat} {γs : List (Option Lifetime)} {k : Nat} {τf : BC.Ty}
    {R : BC.PathElems} {β : Option Lifetime} {P C : BC.Ty}
    (hwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d)
    (hγ : γs.length = (T_d.ctorExists n).length)
    (hτf : (T_d.fieldTypesExists n αs τs γs)[k]? = some τf)
    (hS : BC.Ty.StructAt τf R (.mutBorrow (BC.LftVar.ofOpt β) P C)) (hβ : BC.LftDead Γ β)
    (hts : T_d.TwoStateAt n k R) :
    BC.AdtLftPending Γ αs ∨ ∃ j : Nat, γs[j]? = some β := by
  obtain ⟨⟨T_d'', hd'', hlenα, -⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
  obtain rfl := hd.unique hd''
  simp only [List.length_map] at hlenα
  by_cases hp : BC.AdtLftPending Γ αs
  · exact .inl hp
  have hcons := (hD.typeDecl hd).1
  have hτf' := hτf
  simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hτf'
  obtain ⟨f, hf, hfτ⟩ := Option.map_eq_some_iff.mp hτf'
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [BC.TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      BC.Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hfmem : f ∈ (T_d.ctor n).types := List.mem_of_getElem? hf
  rw [← hfτ] at hS
  rcases BC.Ty.StructAt.substDecl_inv hS with ⟨R₁, R₂, a, rfl, hfa, hta⟩ | ⟨m_d, hfm, hv, hm⟩
  · obtain ⟨f', β_d, p, c, hf', hfm', -⟩ := hts
    rw [hf] at hf'
    cases hf'
    cases structAt_var_prefix hfa hfm'
  · cases m_d with
    | mutBorrow β_d p c =>
        simp only [BC.Ty.substDecl, BC.Ty.mutBorrow.injEq] at hm
        obtain ⟨hβd, -, -⟩ := hm
        obtain ⟨hne, hfree⟩ := structAt_mutBorrow_lft hfm (hcons.2.2.1 _ hctor f hfmem)
        rcases β_d with _ | ⟨a | b⟩
        · exact absurd rfl hne
        · have hall := (hcons.1 _ hctor f hfmem).1 (hfree a rfl)
          have hmemB : a ∈ (T_d.ctorBinders n).lifetimes.map BC.LftBinder.name := by
            simp only [BC.TypeDecl.ctorBinders, List.map_append, List.map_map, List.mem_append]
            rcases Finset.mem_union.mp hall with h | h
            · exact .inl (by simpa [BC.TypeDecl.boundLifetimes] using h)
            · exact .inr (by simpa [BC.TypeDecl.ctorExists, Function.comp_def] using h)
          obtain ⟨l, hl, hla⟩ := List.getElem_of_mem hmemB
          simp only [List.getElem_map] at hla
          have hl' : l < (T_d.ctorBinders n).lifetimes.length := by simpa using hl
          simp only [BC.TypeDecl.substLftVar] at hβd
          rw [← hla, BC.TypeDecl.lftArg_getElem (BC.TypeDecl.ctorBinders_lifetimes_nodup hcons hn) hl'] at hβd
          have hlen : (T_d.ctorBinders n).lifetimes.length =
              T_d.lifetimes.length + (T_d.ctorExists n).length := by
            simp [BC.TypeDecl.ctorBinders]
          by_cases hlp : l < T_d.lifetimes.length
          · exfalso
            have hlα : l < αs.length := by omega
            rw [List.getElem?_map, List.getElem?_append_left (by simpa using hlp),
              List.getElem?_mapIdx, List.getElem?_eq_getElem hlp] at hβd
            simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hlα,
              BC.LftVar.ofOpt_inj] at hβd
            subst hβd
            exact hp ⟨l, hlα, hβ⟩
          · have hj : l - T_d.lifetimes.length < γs.length := by omega
            rw [List.getElem?_map, List.getElem?_append_right (by simpa using Nat.le_of_not_lt hlp),
              List.length_mapIdx, List.getElem?_eq_getElem hj] at hβd
            simp only [Option.map_some, Option.getD_some, BC.LftVar.ofOpt_inj] at hβd
            exact .inr ⟨l - T_d.lifetimes.length, by rw [List.getElem?_eq_getElem hj, hβd]⟩
        · simp only [BC.TypeDecl.substLftVar] at hβd
          cases β with
          | none => simp [BC.LftVar.ofOpt] at hβd
          | some x => simp [BC.LftVar.ofOpt] at hβd
    | var a => exact absurd rfl (hv a)
    | _ => simp only [BC.Ty.substDecl, reduceCtorEq] at hm

/-- **The fold mirror at a folded node** (R-IMG-NEST, folded row; round 18; R-IMG-PATH, round 25:
    the node is read at any path, its own BC view being endable). In a state `E` well formed in
    `Γ` with `hidden_wf`, a dead plain mutable borrow read along `Pb` in the field `k` of an
    unanchored folded value read at a path `Pa` of a binding, whose BC view is endable in a
    weakening `Γ'` and names no hidden lifetime, has its form in `Γ'^E`, or falls into
    `Env.FoldImageResidue`. The fold being unanchored, its fields are tied to the instantiated
    field types in `Γ^E` (the WF clause); the image of the subject in the field type is a dead
    mutable-borrow type whose header is good by Endable-Adt
    (`BC.Ty.Endable.adt_fieldHeader`: single-state, or in a type argument, which names no hidden
    lifetime, so that its obligation lifts to `Γ'^E`), or the residue. -/
theorem Env.form_fold_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {E : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ E ad) (hhw : Env.HiddenWf Γ E) (hle : BC.Ctx.Le Γ Γ')
    {b : Binder} {root : Value} (hm : (b, root) ∈ E.bindings) {Pa : PathElems} {T : String}
    {m : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hn : Read root Pa (.adt T m false hdr τs vs ηs ζ φ)) (hζ : ζ = none)
    (hen : BC.Ty.Endable D Δ.toBC Γ' (Value.adt T m false hdr τs vs ηs ζ φ).toBC)
    (hHFn : ∀ z ∈ E.hidden, z ∉ (Value.adt T m false hdr τs vs ηs ζ φ).toBC.lifetimes)
    {k : Nat} {c : Value}
    (hk : vs[k]? = some c) {Pb : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read c Pb (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' E) ∅ w τ_p ∨ Env.FoldImageResidue D T m hdr τs ηs k c Pb := by
  have hD := hwf.declsWf
  have hX : ∀ z ∈ E.hidden, z ∉ Γ'.live := fun z hz hl =>
    hhw.not_live z hz (BC.Ctx.Le.mem_live_of_live hle hl)
  by_cases hs : c.StructAlong Pb
  swap
  · exact .inr (.inl hs)
  subst hζ
  have hwn := (hwf.bindingsWf _ hm).read_at hn hD
  have hwnBC := hwn.toBC.toWF hwn.toBC_closed
  obtain ⟨T_d, hd, hcons, hαs, hlenτ, -, -, hηs, hlenf, -, hhas, hvals, hτsw⟩ := hwn
  obtain ⟨⟨αs, θ₀⟩, rfl⟩ : ∃ h, hdr = some h := by
    cases hdr with
    | none => exact absurd (hcons.mpr rfl) (by simp)
    | some h => exact ⟨h, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenf hhas
  simp only [Value.toBC, adt_args_coe] at hen hwnBC hHFn
  obtain ⟨hkv, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  have hkτ : k < (T_d.fieldTypesExists m αs τs (ηs.map some)).length := hlenf ▸ hkv
  have htie := hhas trivial k hkv hkτ
  simp only [BC.LftCtx.killOpt, hvk] at htie
  have htie' := HasType.hctx_of_le hhw hle htie
  have hτfw := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenτ.symm hτsw k hkτ
  have hwfv := Values.WellFormed.get hvals k hkv
  rw [hvk] at hwfv
  have hσc : c.toBC.Closed := hwfv.toBC_closed
  have hwσ : c.toBC.WellFormed D Δ.toBC := hwfv.toBC.toWF hσc
  have hτc := (BC.Subtype.closed_iff hD htie').mp hσc
  have hTF := BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie'
  have hst := Read.structAt_toBC hr hs
  simp only [Value.toBC] at hst
  have hτf : (T_d.fieldTypesExists m αs τs (ηs.map some))[k]? =
      some (T_d.fieldTypesExists m αs τs (ηs.map some))[k] := List.getElem?_eq_getElem hkτ
  have hgood : ∀ β P C, BC.Ty.StructAt (T_d.fieldTypesExists m αs τs (ηs.map some))[k]
      (PathElems.toBCS Pb) (.mutBorrow (BC.LftVar.ofOpt β) P C) →
      BC.LftDead (Env.hctx Γ' E) β → BC.Subtype D Δ.toBC (Env.hctx Γ' E) ∅ C P := by
    intro β P C hstτ hβ
    have hβ' : BC.LftDead Γ' β := by
      cases hβ with
      | emptyDead h => exact .emptyDead h
      | dead hα_eq hn' => exact .dead hα_eq fun hl => hn' (Finset.mem_union_left _ hl)
    obtain ⟨-, hPw, hCw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (hstτ.wellFormed hτfw)
    rcases BC.Ty.Endable.adt_fieldHeader hD hwnBC hen hd hτf hstτ hβ' with
      rfl | ⟨h, j, hj, hCs, hPs⟩ | h
    · exact .reflOld rfl
    · have hjl : ∀ z ∈ E.hidden, z ∉ τs[j].lifetimes := fun z hz hl => hHFn z hz (by
          simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τs[j], List.getElem_mem hj, hl⟩)))
      exact Env.hCP_lift_nl hD hX hCw.toL (hCw.closed _) hPw.toL (hPw.closed _)
        (fun z hz hl => hjl z hz (hCs hl)) (fun z hz hl => hjl z hz (hPs hl))
        (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) h
    · /- R-IMG-2ST: the dead `β` is no existential instantiation (those are hidden, live in
         `Γ'^E`), so a lifetime argument is dead (`adt_twoState_ex`): Endable-Adt-Pending makes the
         type forgettable, in `Γ'^E` too (it names no hidden lifetime), and the kill-step of its
         field type is read at the image -/
      have hγ : (ηs.map some).length = (T_d.ctorExists m).length := by
        simpa using (hηs rfl).1
      rcases adt_twoState_ex hD hwnBC hd hγ hτf hstτ hβ' h with hp | ⟨j, hj⟩
      · obtain ⟨T_d', hd', hcase⟩ := BC.Ty.Endable_adt.mp hen
        obtain rfl := hd.unique hd'
        rw [if_pos hp] at hcase
        have hfH := BC.Forgettable.hctx_hidden (Ω := E) hD
          hHFn hwnBC.toL (hwnBC.closed _) hcase
        have hh := hfH.forgetHead hD hwnBC
        simp only [BC.ForgetHead, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
          List.map_id'] at hh
        have hfg := hh T_d hd m (ηs.map some) _ (List.mem_of_getElem? hτf)
        have hkill := BC.Forgettable.forgetAt_kill hD hstτ.forgetAt rfl hτfw hfg
        rw [BC.LftVar.toFree?_ofOpt, BC.LftCtx.kill_eq_of_dead hβ] at hkill
        exact hkill
      · exfalso
        rw [List.getElem?_map] at hj
        obtain ⟨η, hη, rfl⟩ := Option.map_eq_some_iff.mp hj
        have hηH : η ∈ E.hidden := Env.hidden_of_mem_bindings hm
          (hn.hidden_subset η (by simp [Value.hidden, List.mem_of_getElem? hη]))
        cases hβ with
        | emptyDead hα_eq => cases hα_eq
        | dead hα_eq hn' => cases hα_eq; exact hn' ((Env.hctx_live_mem_iff Γ' E η).mpr (.inr hηH))
  rcases DeadFormsImage.form_of_mirror_gen hD hwσ hTF hgood hst with h | h
  · exact .inl h
  · exact .inr (.inr ⟨αs, θ₀, T_d, _, rfl, hd, hτf, h⟩)

/-- An instantiated field type of a well-formed ADT type is well formed. -/
theorem fieldType_wf_e2 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed) {T : String}
    {T_d : BC.TypeDecl} {m : Nat} {αs' : List (Option Lifetime)} {τs' : List BC.Ty}
    {γs : List (Option Lifetime)} {k : Nat} {τf : BC.Ty}
    (hwV : BC.Ty.WellFormed D Δ (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hd : D.HasTypeDecl T T_d) (hτf : (T_d.fieldTypesExists m αs' τs' γs)[k]? = some τf) :
    τf.WellFormed D Δ := by
  obtain ⟨⟨T_d'', hd'', -, hlenτ'⟩, hτsw', -⟩ := BC.Ty.WellFormed.adt_iff.mp hwV
  obtain rfl := hd.unique hd''
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hτf
  exact BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenτ' hτsw' k hk

/-- **The declared dead clause under forgettability** (round 28; `reports/bc3-atk-form.md` §1.2).
    If the ADT type `T<αs, τs>` is forgettable (the `AdtLftForgettable` route: Forgettable-Adt
    checks the declared lifetime constraints at `αs`), every mutable-borrow type `&β mut (P | C)`
    that an instantiated field type reaches through the recursion of `Forgettable`
    (`BC.Ty.ForgetAt`: structural steps and loan contents) has its kill-step clause
    `kill(Γ, β) ⊢ C ≤ P`. Without the forgettability hypothesis this is FALSE: BC's Fold does not
    check the declared constraints (crate D1, kernel-checked by ATK-FORM). -/
theorem Env.fieldTypes_deadClause_of_forgettable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {m : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {k : Nat}
    {τf : BC.Ty} (hwV : BC.Ty.WellFormed D Δ (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hF : BC.Forgettable D Δ Γ ∅ false (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hd : D.HasTypeDecl T T_d) (hτf : (T_d.fieldTypesExists m αs τs γs)[k]? = some τf)
    {β : Option BC.LftVar} {P C : BC.Ty} (hfa : BC.Ty.ForgetAt τf (.mutBorrow β P C)) :
    BC.Subtype D Δ (Γ.killOpt (BC.LftVar.toFree? β)) ∅ C P := by
  have hh := hF.forgetHead hD hwV
  simp only [BC.ForgetHead, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
    List.map_id'] at hh
  exact BC.Forgettable.forgetAt_kill hD hfa rfl (fieldType_wf_e2 hD hwV hd hτf)
    (hh T_d hd m γs _ (List.mem_of_getElem? hτf))

/-- **The dead headers of an instantiated field type of an endable ADT type are good** (round 27;
    the header argument of `Env.form_fold_via`, generalised over the path). Let `T<αs', τs'>` be
    well formed, endable in `Γ'` and name no hidden lifetime of `E`, and let a field type of its
    constructor `m`, instantiated with existentials `γs` that are live in `Γ'^E`, read a dead
    mutable-borrow type `&β mut (P | C)` along a structural path. Then `Γ'^E ⊢ C ≤ P`: by
    Endable-Adt (`BC.Ty.Endable.adt_fieldHeader`), the header is single-state, or in a type
    argument (its obligation lifts to `Γ'^E`, `Env.hCP_lift_nl`), or a declared two-state borrow
    whose lifetime is a dead argument (`adt_twoState_ex`: the ADT type is forgettable, its field
    type's kill-step is read at the header). -/
theorem Env.adt_field_hgood {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {E : Env}
    (hD : D.WellFormed) (hX : ∀ z ∈ E.hidden, z ∉ Γ'.live) {T : String} {T_d : BC.TypeDecl}
    {m : Nat} {αs' : List (Option Lifetime)} {τs' : List BC.Ty} {γs : List (Option Lifetime)}
    {k : Nat} {τf : BC.Ty}
    (hen : BC.Ty.Endable D Δ.toBC Γ' (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hwV : BC.Ty.WellFormed D Δ.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hHFV : ∀ z ∈ E.hidden, z ∉ (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').lifetimes)
    (hd : D.HasTypeDecl T T_d) (hγ : γs.length = (T_d.ctorExists m).length)
    (hγl : ∀ (j : Nat) (β : Option Lifetime), γs[j]? = some β →
      ¬ BC.LftDead (Env.hctx Γ' E) β)
    (hτf : (T_d.fieldTypesExists m αs' τs' γs)[k]? = some τf) (hτfw : τf.WellFormed D Δ.toBC) :
    ∀ (R : BC.PathElems) (β : Option Lifetime) (P C : BC.Ty),
      BC.Ty.StructAt τf R (.mutBorrow (BC.LftVar.ofOpt β) P C) →
      BC.LftDead (Env.hctx Γ' E) β → BC.Subtype D Δ.toBC (Env.hctx Γ' E) ∅ C P := by
  intro R β P C hstτ hβ
  have hβ' : BC.LftDead Γ' β := by
    cases hβ with
    | emptyDead h => exact .emptyDead h
    | dead hα_eq hn' => exact .dead hα_eq fun hl => hn' (Finset.mem_union_left _ hl)
  obtain ⟨-, hPw, hCw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (hstτ.wellFormed hτfw)
  rcases BC.Ty.Endable.adt_fieldHeader hD hwV hen hd hτf hstτ hβ' with
    rfl | ⟨h, j, hj, hCs, hPs⟩ | h
  · exact .reflOld rfl
  · have hjl : ∀ z ∈ E.hidden, z ∉ τs'[j].lifetimes := fun z hz hl => hHFV z hz (by
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr
          (.inr ⟨τs'[j], List.getElem_mem hj, hl⟩)))
    exact Env.hCP_lift_nl hD hX hCw.toL (hCw.closed _) hPw.toL (hPw.closed _)
      (fun z hz hl => hjl z hz (hCs hl)) (fun z hz hl => hjl z hz (hPs hl))
      (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) h
  · rcases adt_twoState_ex hD hwV hd hγ hτf hstτ hβ' h with hp | ⟨j, hj⟩
    · obtain ⟨T_d', hd', hcase⟩ := BC.Ty.Endable_adt.mp hen
      obtain rfl := hd.unique hd'
      rw [if_pos hp] at hcase
      /- the dead clause under forgettability, discharged by Endable-Adt-Pending -/
      have hkill := Env.fieldTypes_deadClause_of_forgettable hD hwV
        (BC.Forgettable.hctx_hidden (Ω := E) hD hHFV hwV.toL (hwV.closed _) hcase) hd hτf
        hstτ.forgetAt
      rw [BC.LftVar.toFree?_ofOpt, BC.LftCtx.kill_eq_of_dead hβ] at hkill
      exact hkill
    · exact absurd hβ (hγl j β hj)

/-- **The residue of the fold mirror through a related ADT type** `T<αs', τs'>` (round 26): the
    subject's path in the field is not structural, or the related instantiated field type leaves
    the structural heads along it (R-IMG-HDR). -/
def Env.FoldViaResidue (D : BC.DeclCtx) (T : String) (m : Nat) (αs' : List (Option Lifetime))
    (τs' : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P : PathElems) : Prop :=
  ¬ c.StructAlong P ∨
    ∃ T_d τf, D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists m αs' τs' (ηs.map some))[k]? = some τf ∧
      DeadFormsImage.MirrorResidue τf (PathElems.toBCS P)

/-- **The fold mirror through a related ADT type** (R-IMG-PATH, former row `foldTie`, round 26). As
    `Env.form_fold_core`, but the endable, well-formed, hidden-free ADT type is `T<αs', τs'>`, to
    whose instantiated field types the fold's own instantiated field types are related
    (`hfs`: Subtype-Adt's variance transport, `BC.TypeDecl.fieldTypes_subtype`, or
    Subtype-AdtStructAdt's field premises). The field is tied to the related field type, whose dead
    headers Endable-Adt checks (`BC.Ty.Endable.adt_fieldHeader` at `T<αs', τs'>`). -/
theorem Env.form_fold_via {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {E : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ E ad) (hhw : Env.HiddenWf Γ E) (hle : BC.Ctx.Le Γ Γ')
    {b : Binder} {root : Value} (hm : (b, root) ∈ E.bindings) {Pa : PathElems} {T : String}
    {m : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hn : Read root Pa (.adt T m false (some (αs, θ₀)) τs vs ηs none φ))
    {αs' : List (Option Lifetime)} {τs' : List BC.Ty}
    (hen : BC.Ty.Endable D Δ.toBC Γ' (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hwV : BC.Ty.WellFormed D Δ.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hHFV : ∀ z ∈ E.hidden, z ∉ (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').lifetimes)
    (hfs : ∀ (T_d : BC.TypeDecl), D.HasTypeDecl T T_d → ∀ k
      (hk : k < (T_d.fieldTypesExists m αs τs (ηs.map some)).length)
      (hk' : k < (T_d.fieldTypesExists m αs' τs' (ηs.map some)).length),
      ∃ Α', BC.Subtype D Δ.toBC (Env.hctx Γ E) Α' (T_d.fieldTypesExists m αs τs (ηs.map some))[k]
        (T_d.fieldTypesExists m αs' τs' (ηs.map some))[k])
    {k : Nat} {c : Value}
    (hk : vs[k]? = some c) {Pb : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read c Pb (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' E) ∅ w τ_p ∨ Env.FoldViaResidue D T m αs' τs' ηs k c Pb := by
  have hD := hwf.declsWf
  have hX : ∀ z ∈ E.hidden, z ∉ Γ'.live := fun z hz hl =>
    hhw.not_live z hz (BC.Ctx.Le.mem_live_of_live hle hl)
  by_cases hs : c.StructAlong Pb
  swap
  · exact .inr (.inl hs)
  have hwn := (hwf.bindingsWf _ hm).read_at hn hD
  obtain ⟨T_d, hd, -, -, -, -, -, hηs, hlenf, -, hhas, hvals, -⟩ := hwn
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenf hhas
  obtain ⟨⟨T_d'', hd'', -, hlenτ'⟩, hτsw', -⟩ := BC.Ty.WellFormed.adt_iff.mp hwV
  obtain rfl := hd.unique hd''
  obtain ⟨hkv, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  have hkτ : k < (T_d.fieldTypesExists m αs τs (ηs.map some)).length := hlenf ▸ hkv
  have hkτ' : k < (T_d.fieldTypesExists m αs' τs' (ηs.map some)).length := by
    simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hkτ
  have htie := hhas trivial k hkv hkτ
  simp only [BC.LftCtx.killOpt, hvk] at htie
  obtain ⟨Α₁, hf₁⟩ := hfs T_d hd k hkτ hkτ'
  have htie' : HasType D Δ (Env.hctx Γ' E) _ c (T_d.fieldTypesExists m αs' τs' (ηs.map some))[k] :=
    HasType.hctx_of_le hhw hle (BC.Subtype.trans
      (BC.Subtype.mono_alpha htie Finset.subset_union_left)
      (BC.Subtype.mono_alpha hf₁ Finset.subset_union_right))
  have hτfw := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := m) (αs := αs')
    (γs := ηs.map some) hD hd hlenτ' hτsw' k hkτ'
  have hwfv := Values.WellFormed.get hvals k hkv
  rw [hvk] at hwfv
  have hσc : c.toBC.Closed := hwfv.toBC_closed
  have hwσ : c.toBC.WellFormed D Δ.toBC := hwfv.toBC.toWF hσc
  have hτc := (BC.Subtype.closed_iff hD htie').mp hσc
  have hTF := BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie'
  have hst := Read.structAt_toBC hr hs
  simp only [Value.toBC] at hst
  have hτf : (T_d.fieldTypesExists m αs' τs' (ηs.map some))[k]? =
      some (T_d.fieldTypesExists m αs' τs' (ηs.map some))[k] := List.getElem?_eq_getElem hkτ'
  have hgood := Env.adt_field_hgood hD hX hen hwV hHFV hd (by simpa using (hηs rfl).1)
    (fun j β hj hβ => by
      rw [List.getElem?_map] at hj
      obtain ⟨η, hη, rfl⟩ := Option.map_eq_some_iff.mp hj
      have hηH : η ∈ E.hidden := Env.hidden_of_mem_bindings hm
        (hn.hidden_subset η (by simp [Value.hidden, List.mem_of_getElem? hη]))
      cases hβ with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn' => cases hα_eq; exact hn' ((Env.hctx_live_mem_iff Γ' E η).mpr (.inr hηH)))
    hτf hτfw (PathElems.toBCS Pb)
  rcases DeadFormsImage.form_of_mirror_gen hD hwσ hTF hgood hst with h | h
  · exact .inl h
  · exact .inr (.inr ⟨T_d, _, hd, hτf, h⟩)

/-- **The fold mirror at a first blocker** (R-IMG-NEST, folded row; round 18): `Env.form_fold_core`
    at a folded value read at a visible path `Pa` of a binding whose BC view is endable in `Γ'` and
    names no hidden lifetime (`endable` and the lifetimes reach the fold's BC view along `Pa`). -/
theorem Env.form_fold_at {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {E : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ E ad) (hhw : Env.HiddenWf Γ E) (hle : BC.Ctx.Le Γ Γ')
    {b : Binder} {root : Value} (hm : (b, root) ∈ E.bindings)
    (hEr : BC.Ty.Endable D Δ.toBC Γ' root.toBC)
    (hHF : ∀ z ∈ E.hidden, z ∉ root.toBC.lifetimes) {Pa : PathElems}
    (hvis : root.VisibleAlong Pa) {T : String} {m : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hn : Read root Pa (.adt T m false hdr τs vs ηs ζ φ)) {k : Nat} {c : Value}
    (hk : vs[k]? = some c) {Pb : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read c Pb (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' E) ∅ w τ_p ∨ Env.FoldImageResidue D T m hdr τs ηs k c Pb :=
  Env.form_fold_core hwf hhw hle hm hn
    (Value.AnchorsHidden.read_visible (hhw.2.2.2 _ root hm) hvis hn).1
    (DeadFormsImage.endable_of_visible Pa root hEr hvis hn)
    (fun z hz hl => hHF z hz (Read.toBC_lifetimes_subset hn hvis hl)) hk hr

/-- **The residue of the activated-reserved-loan mirror at a first blocker**: the content is not a
    fake mutable loan entered at its loan along a structural path (R-IMG-PATH), or the future type
    leaves the structural heads along it (R-IMG-HDR), or the content is re-checked against a
    loan- or reserved-borrow-headed future type (`DeadFormsImage.LoanHeaded`). -/
def Env.ArlImageResidue (τ_f : BC.Ty) (c : Value) (P : PathElems) : Prop :=
  (¬ ∃ γ v P', c = .fakeMutLoan γ v ∧ P = .loan :: P' ∧ v.StructAlong P') ∨
    ∃ γ v P', c = .fakeMutLoan γ v ∧ P = .loan :: P' ∧ v.StructAlong P' ∧
      (DeadFormsImage.MirrorResidue τ_f (PathElems.toBCS P') ∨ DeadFormsImage.LoanHeaded τ_f)

/-- **The activated-reserved-loan mirror at a first blocker** (R-IMG-NEST, ARL row; round 19). In a
    state `E` well formed in `Γ` with `hidden_wf`, a dead plain mutable borrow read in the content
    of an activated reserved loan read at a visible path `Pa` of a binding whose BC view is endable
    in a weakening `Γ'` and names no hidden lifetime has its form in `Γ'^E`, or falls into
    `Env.ArlImageResidue`: the WF tie of the content against `⌊β mut τ_f⌋`, `τ_f` endable by
    Endable-ReservedLoan, read by `DeadFormsImage.form_of_arlContent`. -/
theorem Env.form_arl_at {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {E : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ E ad) (hhw : Env.HiddenWf Γ E) (hle : BC.Ctx.Le Γ Γ')
    {b : Binder} {root : Value} (hm : (b, root) ∈ E.bindings)
    (hEr : BC.Ty.Endable D Δ.toBC Γ' root.toBC)
    (hHF : ∀ z ∈ E.hidden, z ∉ root.toBC.lifetimes) {Pa : PathElems}
    (hvis : root.VisibleAlong Pa) {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hn : Read root Pa (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) {Pb : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read c Pb (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' E) ∅ w τ_p ∨ Env.ArlImageResidue τ_f c Pb := by
  have hD := hwf.declsWf
  have hX : ∀ z ∈ E.hidden, z ∉ Γ'.live := fun z hz hl =>
    hhw.not_live z hz (BC.Ctx.Le.mem_live_of_live hle hl)
  by_cases hsh : ∃ γ v P', c = .fakeMutLoan γ v ∧ Pb = .loan :: P' ∧ v.StructAlong P'
  swap
  · exact .inr (.inl hsh)
  obtain ⟨γ, v, P', rfl, rfl, hs⟩ := hsh
  have hrv : Read v P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
    simp only [Value.childAt, Option.some.injEq] at hd
    subst hd
    exact hdr
  have hwn := (hwf.bindingsWf _ hm).read_at hn hD
  have hen := DeadFormsImage.endable_of_visible Pa root hEr hvis hn
  have hsubN := Read.toBC_lifetimes_subset hn hvis
  obtain ⟨-, hwBC, hwvl, htie⟩ := hwn
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hen hsubN hwBC htie
  obtain ⟨-, hτfend, -⟩ := BC.Ty.Endable_resLoan.mp hen
  obtain ⟨-, -, -, -, hτfw, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwBC
  have hτHF : ∀ z ∈ E.hidden, z ∉ τ_f.lifetimes := fun z hz hl => hHF z hz (hsubN (by
    simp only [BC.Ty.lifetimes, Finset.mem_union]
    exact .inr hl))
  have htr := DeadFormsImage.MirrorTransfer.hctx_nl hD hX hτfw hτHF
  have htie' := HasType.hctx_of_le hhw hle htie
  have hσc : (Value.fakeMutLoan γ v).toBC.Closed := hwvl.toBC_closed
  have hwu := hwvl.toBC.toWF hσc
  have hτc := (BC.Subtype.closed_iff hD htie').mp hσc
  have hTF := BC.Subtype.toTransFreeRec hD hwu hσc hτc htie'
  have hst := Read.structAt_toBC hrv hs
  simp only [Value.toBC] at hst
  have hu : (Value.fakeMutLoan γ v).toBC = BC.Ty.mutLoan (BC.LftVar.ofOpt γ) v.toBC := by
    simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
  rcases DeadFormsImage.form_of_arlContent hD hu rfl hwu hTF hτfend htr hst with h | h | h
  · exact .inl h
  · exact .inr (.inr ⟨γ, v, P', rfl, rfl, hs, .inl h⟩)
  · exact .inr (.inr ⟨γ, v, P', rfl, rfl, hs, .inr h⟩)

/-- **Forgettability descends to a visible child**: the BC view of a visible child of a
    well-formed value whose BC view is forgettable is forgettable (`BC.Forgettable.forgetHead`).
    A copy of `Value.toBC_forgettable_visibleChild` (`Refinement/CyclicRevealed.lean`, downstream
    of this file), for `node_tie`; that one can become an alias of this one. -/
theorem Value.toBC_forgettable_visibleChild_e2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {v c : Value} {e : PathElem} {Α : BC.LftSet} {inside : Bool}
    (hw : v.toBC.WellFormed D Δ.toBC) (hc : v.visibleChildAt e = some c)
    (hf : BC.Forgettable D Δ.toBC Γ Α inside v.toBC) :
    ∃ Α' inside', BC.Forgettable D Δ.toBC Γ Α' inside' c.toBC := by
  have hh := hf.forgetHead hD hw
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh _ (List.mem_map_of_mem (List.getElem_mem hi))⟩
      | _ => simp [Value.visibleChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              simp only [Value.toBC, BC.ForgetHead] at hh
              exact ⟨_, _, hh _ (List.mem_map_of_mem (List.getElem_mem hi))⟩
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh.2⟩
      | _ => simp [Value.visibleChildAt] at hc
  | fakeMutLoan α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh.2.1⟩
      | _ => simp [Value.visibleChildAt] at hc
  | shrLoan vis ℓ α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases vis with
          | true =>
              simp only [Value.toBC, BC.ForgetHead] at hh
              exact ⟨_, _, hh.2.1⟩
          | false =>
              simp only [Value.toBC] at hf
              exact ⟨_, _, hf⟩
      | _ => simp [Value.visibleChildAt] at hc
  | resLoan res ℓ α₀ α τ_p d vis β₀ β τ_f τs =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC, BC.ForgetHead] at hh
              exact ⟨_, _, hh.1.2⟩
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | box d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh⟩
      | _ => simp [Value.visibleChildAt] at hc
  | ifThenElse s b d τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases b with
          | true =>
              simp only [Value.toBC, if_true, BC.ForgetHead] at hh
              exact ⟨_, _, hh.1⟩
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, if_false, BC.ForgetHead] at hh
              exact ⟨_, _, hh.2⟩
      | _ => simp [Value.visibleChildAt] at hc
  | _ => cases e with | _ => simp [Value.visibleChildAt] at hc

/-- `Value.toBC_forgettable_visibleChild_e2` along a visible path. -/
theorem Value.toBC_forgettable_visibleAlong_e2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    (hD : D.WellFormed) {Q : PathElems} :
    ∀ {v y : Value} {Α : BC.LftSet} {inside : Bool},
      (∃ Α' a, v.WellFormed D Δ Γw Α' a) → v.VisibleAlong Q → Read v Q y →
      BC.Forgettable D Δ.toBC Γ Α inside v.toBC →
      ∃ Α' inside', BC.Forgettable D Δ.toBC Γ Α' inside' y.toBC := by
  induction Q with
  | nil =>
      intro v y Α inside _ _ hr hf
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      exact ⟨_, _, hf⟩
  | cons e Q ih =>
      intro v y Α inside hwf hv hr hf
      obtain ⟨Α₀, a, hw⟩ := hwf
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c :=
        Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      obtain ⟨Α₁, inside₁, hf₁⟩ :=
        Value.toBC_forgettable_visibleChild_e2 hD (hw.weak hD).toBCWF hc hf
      exact ih ⟨_, _, hw.read_at (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩) hD⟩ hcQ hr' hf₁

end BorrowCheck.LLBCA

/-! ## From `PinnedFormSteps.lean` -/

namespace BorrowCheck.LLBCA.PinnedFormSteps

open BorrowCheck BorrowCheck.LLBCA
open BorrowCheck.BC (LftCtx)
open BorrowCheck.LLBCA.DeadFormsImage (MirrorResidue)

/-- The stored type `τ_c` and the content `c` of a pinned or cyclic mutable borrow `u`. -/
def PinnedStored (u c : Value) (τ_c : BC.Ty) : Prop :=
  (∃ ℓ' α₀' β τ'_p_0 τ'_p, u = .pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c c) ∨
    ∃ ℓ' Α_c α τ'_p_0 τ'_p τ_c_0, u = .cyclicMutBorrow ℓ' Α_c α τ'_p_0 τ'_p τ_c_0 τ_c c

/-- The shapes whose content is tied by a WF `Forgettable` (`Env.wfForgettableDeadForm`): `⊥(some …)`,
    VML, non-reserved RL, CRL. -/
def ForgetShape (u : Value) : Prop :=
  (∃ v τ, u = .bot (some v) τ) ∨
    (∃ α₀ α v τ_f τs, u = .virtualMutLoan α₀ α v τ_f τs) ∨
    (∃ ℓ α₀ α τ_p v vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs) ∨
    (∃ vis ℓ Α_c β₀ β τ_f τs v, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) ∨
    (∃ α τ_p_0 τ_p τ_c_0 τ_c v, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v)) ∨
    (∃ α τ₀ τ v, u = .deadShrBorrow α τ₀ τ (some v))

/-- A read either follows a structural path, or stops at its first non-structural step. -/
theorem read_struct_or_stop {r : Value} :
    ∀ {c : Value} {P : PathElems}, Read c P r →
      c.StructAlong P ∨ ∃ Pa e Pb n c', P = Pa ++ e :: Pb ∧ c.StructAlong Pa ∧ Read c Pa n ∧
        n.childAt e = some c' ∧ Read c' Pb r ∧ ¬ n.StructAlong [e]
  | c, [], _ => .inl trivial
  | c, e :: P, hr => by
      obtain ⟨c₁, hc, hr₁⟩ := Read.cons_iff.mp hr
      have hr1 : Read c [e] c₁ := Read.cons_iff.mpr ⟨c₁, hc, .base rfl rfl⟩
      by_cases hse : c.StructAlong [e]
      · rcases read_struct_or_stop hr₁ with hs | ⟨Pa, e', Pb, n, c', hP, hs, hn, hc', hr', hns⟩
        · exact .inl (Value.StructAlong.append hr1 hse hs)
        · exact .inr ⟨e :: Pa, e', Pb, n, c', by simp [hP], Value.StructAlong.append hr1 hse hs,
            Read.cons_iff.mpr ⟨c₁, hc, hn⟩, hc', hr', hns⟩
      · exact .inr ⟨[], e, P, c, c₁, rfl, trivial, .base rfl rfl, hc, hr₁, hse⟩

/-- A read either follows a BC-visible path, or stops at its first non-visible step. -/
theorem read_visible_or_stop {r : Value} :
    ∀ {c : Value} {P : PathElems}, Read c P r →
      c.VisibleAlong P ∨ ∃ Pa e Pb n c', P = Pa ++ e :: Pb ∧ c.VisibleAlong Pa ∧ Read c Pa n ∧
        n.childAt e = some c' ∧ Read c' Pb r ∧ ¬ n.VisibleAlong [e]
  | c, [], _ => .inl (Value.visibleAlong_nil c)
  | c, e :: P, hr => by
      obtain ⟨c₁, hc, hr₁⟩ := Read.cons_iff.mp hr
      have hr1 : Read c [e] c₁ := Read.cons_iff.mpr ⟨c₁, hc, .base rfl rfl⟩
      by_cases hse : c.VisibleAlong [e]
      · rcases read_visible_or_stop hr₁ with hs | ⟨Pa, e', Pb, n, c', hP, hs, hn, hc', hr', hns⟩
        · exact .inl ((Read.visibleAlong_append hr1 P).mpr ⟨hse, hs⟩)
        · exact .inr ⟨e :: Pa, e', Pb, n, c', by simp [hP],
            (Read.visibleAlong_append hr1 Pa).mpr ⟨hse, hs⟩,
            Read.cons_iff.mpr ⟨c₁, hc, hn⟩, hc', hr', hns⟩
      · exact .inr ⟨[], e, P, c, c₁, rfl, Value.visibleAlong_nil c, .base rfl rfl, hc, hr₁, hse⟩

/-- Endability is read down a structural path (Endable-Box, -Tuple, -Cons and the unconditional
    recursion of Endable-MutableBorrow into the current type). -/
theorem endable_structAt {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} :
    ∀ {τ R m}, BC.Ty.StructAt τ R m → τ.Endable D Δ Γ → m.Endable D Δ Γ := by
  intro τ R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hend => ih (BC.Ty.Endable_box.mp hend)
  | tuple hget _ ih =>
      exact fun hend => ih (BC.Ty.Endable_tuple.mp hend _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hend => ih (BC.Ty.Endable_cons.mp hend _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih =>
      intro hend
      cases hend with
      | mutBorrow heq _ hc =>
          injection heq with _ _ h3
          subst h3
          exact ih hc
      | _ => cases ‹_ = _›

/-- The current type of an endable mutable-borrow type is endable. -/
theorem endable_mutBorrow_cur {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {β : Option BC.LftVar} {P C : BC.Ty}
    (hend : (BC.Ty.mutBorrow β P C).Endable D Δ Γ) : C.Endable D Δ Γ := by
  cases hend with
  | mutBorrow heq _ hc =>
      injection heq with _ _ h3
      subst h3
      exact hc
  | _ => cases ‹_ = _›

/-- The current of a mutable-borrow type below a trans-free subtyping between mutable-borrow
    types, unless the step is Subtype-MutableBorrow-Dead-Right (which does not compare the
    currents): then the target view is dead and the source borrow is forgettable. -/
theorem subtypeTF_mutBorrow_cur {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {α β : Option BC.LftVar} {P₀ C₀ P₁ C₁ : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α P₀ C₀) (.mutBorrow β P₁ C₁)) :
    (∃ Α', BC.Subtype D Δ Γ Α' C₀ C₁) ∨
      (BC.LftDead Γ (BC.LftVar.toFree? β) ∧ BC.Forgettable D Δ Γ Α false (.mutBorrow α P₀ C₀)) := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, -, rfl⟩ := he
      exact .inl ⟨Α, .reflOld rfl⟩
  | mutBorrow h0 h1 _ _ hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨-, -, rfl⟩ := h0
      obtain ⟨-, -, rfl⟩ := h1
      exact .inl ⟨_, hc.toSubtype⟩
  | mutBorrowDeadRight h1 hdead hf _ _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨hβ, rfl, rfl⟩ := h1
      subst hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt]
      exact .inr ⟨hdead, hf⟩
  | _ => exfalso; simp_all

/-- The BC view of a PMB/CMB is a mutable-borrow type whose current is the stored type. -/
theorem pinnedStored_toBC {u c : Value} {τ_c : BC.Ty} (h : PinnedStored u c τ_c) :
    ∃ β τ'_p, u.toBC = .mutBorrow β τ'_p τ_c := by
  rcases h with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ | ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩
  · exact ⟨_, _, by simp only [Value.toBC]; rfl⟩
  · exact ⟨_, _, by simp only [Value.toBC]; rfl⟩

/-- The WF tie of a PMB/CMB: its content has its stored type. -/
theorem pinnedStored_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx} {Α : BC.LftSet}
    {ad : Bool} {u c : Value} {τ_c : BC.Ty} (h : PinnedStored u c τ_c)
    (hwf : u.WellFormed D Δ K Α ad) : ∃ Α', HasType D Δ K Α' c τ_c := by
  rcases h with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ | ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩
  · obtain ⟨-, -, htie, -⟩ := hwf
    exact ⟨_, htie⟩
  · obtain ⟨-, -, htie, -⟩ := hwf
    exact ⟨_, htie⟩

/-- The stored type of a well-formed PMB/CMB is well formed. -/
theorem pinnedStored_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx} {Α : BC.LftSet}
    {ad : Bool} {u c : Value} {τ_c : BC.Ty} (h : PinnedStored u c τ_c)
    (hwf : u.WellFormed D Δ K Α ad) : BC.Ty.WellFormed D Δ.toBC τ_c := by
  rcases h with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ | ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩
  · obtain ⟨-, -, -, -, -, hτcw, -⟩ := hwf
    exact hτcw
  · obtain ⟨-, -, -, -, -, hτcw, -⟩ := hwf
    exact hτcw

/-- A structural path is a visible one. -/
theorem structAlong_visible_e2 : ∀ {n : Value} {P : PathElems}, n.StructAlong P → n.VisibleAlong P
  | _, [], _ => Value.visibleAlong_nil _
  | n, e :: P, h => by
      cases n with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, h'⟩ := h
              exact ⟨v, hv, structAlong_visible_e2 h'⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | box v =>
          cases e with
          | deref => exact structAlong_visible_e2 (n := v) h
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref => exact structAlong_visible_e2 (n := v) h
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | adt T m cons hdr τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, h'⟩ := h
                  exact ⟨v, hv, structAlong_visible_e2 h'⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  exact (show False from h).elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
      | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot
      | fnPtr | ifThenElse =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              exact (show False from h).elim

/-- A `⊥` step enters a `⊥(some …)`, a `ForgetShape`. -/
theorem bot_step_forgetShape {n c' : Value} (hc : n.childAt .bot = some c') : ForgetShape n := by
  cases n with
  | bot o τ =>
      cases o with
      | none => exact (Value.childAt_botNone hc).elim
      | some v => exact .inl ⟨v, τ, rfl⟩
  | deadMutBorrow α a b c d o =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some v => exact .inr (.inr (.inr (.inr (.inl ⟨α, a, b, c, d, v, rfl⟩))))
  | deadShrBorrow α a b o =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some v => exact .inr (.inr (.inr (.inr (.inr ⟨α, a, b, v, rfl⟩))))
  | _ => simp [Value.childAt] at hc

/-- A step out of a node that is no `ForgetShape` is no `⊥` step. -/
theorem childAt_ne_bot {n c' : Value} {e : PathElem} (hc : n.childAt e = some c')
    (hfs : ¬ ForgetShape n) : e ≠ .bot := fun he => hfs (bot_step_forgetShape (he ▸ hc))

/-- A PMB/CMB is no `ForgetShape`. -/
theorem pinnedStored_not_forget {n c' : Value} {τ_c : BC.Ty} (h : PinnedStored n c' τ_c) :
    ¬ ForgetShape n := by
  rcases h with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ | ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩
  · intro hf
    simp [ForgetShape] at hf
  · intro hf
    simp [ForgetShape] at hf

/-- **The path nodes** (R-IMG-PATH, round 25): a node `n` entered by a non-structural step `e`
    that is neither a PMB/CMB, nor a `⊥`/VML/`RL(false)`/CRL, nor a type-variable payload, is a fake
    mutable loan, a shared loan, a visible reserved loan, a conditional, an activated reserved loan
    or borrow, or a folded value. -/
theorem pathNode_cases {n c' : Value} {e : PathElem} (hc : n.childAt e = some c')
    (hns : ¬ n.StructAlong [e]) (hps : ¬ ∃ τ_c, PinnedStored n c' τ_c) (hfs : ¬ ForgetShape n)
    (hev : e ≠ .var) :
    (∃ γ, n = .fakeMutLoan γ c' ∧ e = .loan) ∨
      (∃ vis ℓ α, n = .shrLoan vis ℓ α c' ∧ e = .loan) ∨
      (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs,
        n = .resLoan true ℓ α₀ α τ_p c' vis β₀ β τ_f τs ∧ e = .loan) ∨
      (∃ s b τ_i_0 τ, n = .ifThenElse s b c' τ_i_0 τ ∧ e = .ifThenElse) ∨
      (∃ a τ_p τ_c β τ_f, n = .activatedResLoan a τ_p τ_c β τ_f c' ∧ e = .loan) ∨
      (∃ α τ_p β τ_f, n = .activatedResBorrow α τ_p β τ_f c' ∧ e = .loan) ∨
      ∃ T m hdr τs vs ηs ζ φ k,
        n = .adt T m false hdr τs vs ηs ζ φ ∧ e = .field k ∧ vs[k]? = some c' := by
  cases n with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      exact nomatch hc.symm.trans (Value.childAt_of_isLeaf rfl e)
  | deadMutBorrow α a b c d o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v => exact (hfs (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, v, rfl⟩)))))).elim
  | deadShrBorrow α a b o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v => exact (hfs (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, v, rfl⟩)))))).elim
  | var x v =>
      cases e with
      | var => exact absurd rfl hev
      | _ => simp [Value.childAt] at hc
  | box v =>
      cases e with
      | deref => exact absurd (by simp [Value.StructAlong]) hns
      | _ => simp [Value.childAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      cases e with
      | deref => exact absurd (by simp [Value.StructAlong]) hns
      | _ => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact absurd ⟨c', hc, trivial⟩ hns
      | _ => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact absurd ⟨τ_c, .inl ⟨ℓ, α₀, β, τ_p_0, τ_p, rfl⟩⟩ hps
      | _ => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact absurd ⟨τ_c, .inr ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, rfl⟩⟩ hps
      | _ => simp [Value.childAt] at hc
  | virtualMutLoan α₀ α v τ_f τs =>
      exact absurd (.inr (.inl ⟨α₀, α, v, τ_f, τs, rfl⟩)) hfs
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      exact absurd (.inr (.inr (.inr (.inl ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, v, rfl⟩)))) hfs
  | bot o τ =>
      cases o with
      | none => exact (Value.childAt_botNone hc).elim
      | some v => exact absurd (.inl ⟨v, τ, rfl⟩) hfs
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | false => exact absurd (.inr (.inr (.inl ⟨ℓ, α₀, α, τ_p, v, vis, β₀, β, τ_f, τs, rfl⟩))) hfs
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inl ⟨ℓ, α₀, α, τ_p, vis, β₀, β, τ_f, τs, rfl, rfl⟩))
          | _ => simp [Value.childAt] at hc
  | fakeMutLoan γ v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl ⟨γ, rfl, rfl⟩
      | _ => simp [Value.childAt] at hc
  | shrLoan vis ℓ α v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inl ⟨vis, ℓ, α, rfl, rfl⟩)
      | _ => simp [Value.childAt] at hc
  | ifThenElse s b v τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr (.inl ⟨s, b, τ_i_0, τ, rfl, rfl⟩)))
      | _ => simp [Value.childAt] at hc
  | activatedResLoan a τ_p τ_c β τ_f v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inl ⟨a, τ_p, τ_c, β, τ_f, rfl, rfl⟩))))
      | _ => simp [Value.childAt] at hc
  | activatedResBorrow α τ_p β τ_f v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨α, τ_p, β, τ_f, rfl, rfl⟩)))))
      | _ => simp [Value.childAt] at hc
  | adt T m cons hdr τs vs ηs ζ φ =>
      cases e with
      | field k =>
          simp only [Value.childAt] at hc
          cases cons with
          | true => exact absurd ⟨c', hc, trivial⟩ hns
          | false =>
              exact .inr (.inr (.inr (.inr (.inr (.inr
                ⟨T, m, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hc⟩)))))
      | _ => simp [Value.childAt] at hc

/-! ### Peeling the `…-Right` rules along a structural path (R-IMG-HDR, round 27) -/

/-- Structural paths compose. -/
theorem structAt_append_e2 {σ N u : BC.Ty} {Q₁ Q₂ : BC.PathElems}
    (h₁ : BC.Ty.StructAt σ Q₁ N) (h₂ : BC.Ty.StructAt N Q₂ u) :
    BC.Ty.StructAt σ (Q₁ ++ Q₂) u := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)

/-- A node strictly above the end of a structural path has a structural head. -/
theorem structHead_of_structAt_cons {σ u : BC.Ty} {e : BC.PathElem} {Q : BC.PathElems}
    (h : BC.Ty.StructAt σ (e :: Q) u) : σ.StructHead := by
  cases h with
  | box _ => trivial
  | tuple _ _ => trivial
  | cons _ _ => trivial
  | mutBorrow _ => trivial

/-- A node tied to a type forgettable at `∅` is forgettable (Forgettable-Subtype). -/
theorem forgettable_of_tie_e2 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {σ V : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α σ V) (hF : BC.Forgettable D Δ Γ ∅ false V) :
    ∃ Α₀ i₀, BC.Forgettable D Δ Γ Α₀ i₀ σ :=
  ⟨Α, false, .subtype h.toSubtype (hF.mono_alpha (Finset.empty_subset _))⟩

/-- A structurally headed type below an ADT type is a constructor type (Subtype-Cons-Adt). -/
theorem cons_of_structHead_adt {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {σ : BC.Ty} {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (hσ : σ.StructHead) (h : BC.SubtypeTF D Δ Γ Α σ (.adt T αs τs)) :
    ∃ T' n τs' υs, σ = .cons T' n τs' υs := by
  cases h with
  | refl h0 =>
      subst h0
      exact absurd hσ id
  | consAdt _ h0 => exact ⟨_, _, _, _, h0⟩
  | adt h0 | adtStructAdt _ h0 =>
      subst h0
      exact absurd hσ id
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | symbolicLeft h0 | ifThenElse h0
  | shrBorrow h0 | mutLoan h0 | shrLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | mutLoanDeadLeft h0 | shrLoanDeadLeft h0
  | adtStruct _ h0 | fnPtr h0 =>
      subst h0
      exact absurd hσ id
  | mutBorrow _ h1 | box _ h1 | tuple _ h1 | cons _ h1 | bot _ h1 | mutLoanRightForget _ h1
  | mutLoanRight _ h1 | shrLoanRight _ h1 | resLoanRight h1 | resBorrowRight h1
  | mutBorrowDeadRight h1 | shrBorrowDeadRight h1 =>
      cases h1

/-! ### A generic peel (round 29): target types closed under the peel's steps -/

/-- **The closure properties a peel reads of its target types** `G` (round 29), in the tie context
    `Γ₁`: the structural children, the contents of loans, the future of a
    reserved loan (as `⌊β mut τ_f⌋`, Subtype-ReservedLoan-Right) and the borrow of a reserved
    borrow (as `&β mut (τ_f | τ_p)`, Subtype-ReservedBorrow-Right) stay in `G`; an ADT type of `G`
    is forgettable in `Γ₁`, or a residue `R`, or its instantiated field types (existential-free
    constructors) are in `G`. Endable types and the field types of a non-pending endable ADT type
    are the instances (`Env.FieldGood`). The good headers of the dead mutable-borrow types of `G`,
    read at the final node, are a premise of `mirror_nodeG` (round 30: so that a peel can also run
    in a tie context in which they are not available, `node_tie`). -/
structure PeelGood (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₁ : LftCtx) (G R : BC.Ty → Prop) :
    Prop where
  box : ∀ τ, G (.box τ) → G τ
  tuple : ∀ τs τ, G (.tuple τs) → τ ∈ τs → G τ
  cons : ∀ T n τs υs υ, G (.cons T n τs υs) → υ ∈ υs → G υ
  mutBorrow : ∀ β P C, G (.mutBorrow β P C) → G C
  mutLoan : ∀ a t, G (.mutLoan a t) → G t
  shrLoan : ∀ a t, G (.shrLoan a t) → G t
  resLoan : ∀ a p c b f, G (.resLoan a p c b f) → G (.mutLoan b f)
  resBorrow : ∀ a p b f, G (.resBorrow a p b f) → G (.mutBorrow b f p)
  adt : ∀ T αs τs, G (.adt T αs τs) →
    BC.Forgettable D Δ Γ₁ ∅ false (.adt T αs τs) ∨ R (.adt T αs τs) ∨
      ∀ (T_d : BC.TypeDecl) (n k : Nat) (τf : BC.Ty) (αs' : List (Option Lifetime)),
        αs = αs'.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d → T_d.ctorExists n = [] →
        (T_d.fieldTypes n αs' τs)[k]? = some τf → G τf

/-- `G` is closed under structural paths. -/
theorem PeelGood.structAt {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ : LftCtx}
    {G R : BC.Ty → Prop} (hG : PeelGood D Δ Γ₁ G R) :
    ∀ {τ Q m}, BC.Ty.StructAt τ Q m → G τ → G m := by
  intro τ Q m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hg => ih (hG.box _ hg)
  | tuple hget _ ih => exact fun hg => ih (hG.tuple _ _ hg (List.mem_of_getElem? hget))
  | cons hget _ ih => exact fun hg => ih (hG.cons _ _ _ _ _ hg (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hg => ih (hG.mutBorrow _ _ _ hg)

/-- **The head inversion, generic** (`BC.SubtypeInvNodes.headInv` for a `PeelGood` target): a
    structurally headed `σ ≤ U` with `U ∈ G` is forgettable (Subtype-Bot, -RightForget), or tied to
    a `V ∈ G` that is structurally headed or an ADT type (the `…-Right` rules peeled). -/
theorem headInvG {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ : LftCtx} {G R : BC.Ty → Prop}
    (hG : PeelGood D Δ Γ₁ G R) {σ : BC.Ty} (hσ : σ.StructHead) :
    ∀ (U : BC.Ty) {Α : BC.LftSet}, BC.SubtypeTF D Δ Γ₁ Α σ U → G U →
      (∃ Α₀ i₀, BC.Forgettable D Δ Γ₁ Α₀ i₀ σ) ∨
        ∃ Α' V, BC.SubtypeTF D Δ Γ₁ Α' σ V ∧ G V ∧
          (V.StructHead ∨ ∃ T αs τs, V = .adt T αs τs)
  | U, Α, h, hg => by
    have hh := h
    cases h with
    | refl h0 =>
        subst h0
        exact .inr ⟨Α, σ, hh, hg, .inl hσ⟩
    | mutBorrow h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hg, .inl trivial⟩
    | box h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hg, .inl trivial⟩
    | tuple h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hg, .inl trivial⟩
    | cons h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hg, .inl trivial⟩
    | consAdt _ h0 h1 =>
        subst h0 h1
        exact .inr ⟨Α, _, hh, hg, .inr ⟨_, _, _, rfl⟩⟩
    | bot h0 h1 hf _ _ =>
        subst h0 h1
        exact .inl ⟨_, _, hf⟩
    | mutLoanRightForget h0 h1 _ hf =>
        subst h0 h1
        exact .inl ⟨_, _, hf⟩
    | mutBorrowDeadRight _ _ hf _ _ | shrBorrowDeadRight _ _ hf _ =>
        exact .inl ⟨_, _, hf⟩
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact headInvG hG hσ _ hsub (hG.mutLoan _ _ hg)
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact headInvG hG hσ _ hsub (hG.shrLoan _ _ hg)
    | resLoanRight h1 _ _ _ hsub _ _ =>
        subst h1
        exact headInvG hG hσ _ hsub (hG.resLoan _ _ _ _ _ hg)
    | resBorrowRight h1 hsub _ =>
        subst h1
        exact headInvG hG hσ _ hsub (hG.resBorrow _ _ _ _ hg)
    | literalValue h0 _ | symbolicElim h0 _ | symbolicSubtype h0 _ _ | symbolicLeft h0 _
    | ifThenElse h0 _ _ _ | shrBorrow h0 _ _ _ | mutLoan h0 _ _ _ | shrLoan h0 _ _ _
    | resLoan h0 _ _ _ _ _ _ _ | resBorrow h0 _ _ _ _ _ _ | resLoanLeft h0 _ _ _ _ _ _ _
    | resBorrowLeft h0 _ _ | shrLoanSubsumed h0 _ _ _ _ | mutLoanDeadLeft h0 _ _ _
    | shrLoanDeadLeft h0 _ _ _ | adt h0 _ _ _ _ _ _ _ _ _ | adtStruct _ h0 _ _ _ _ _ _ _ _ _ _ _ _
    | adtStructAdt _ h0 _ _ _ _ _ _ _ _ _ _ _ | fnPtr h0 _ _ =>
        subst h0
        exact absurd hσ id
termination_by U => BC.SubtypeInvNodes.loanDepth U
decreasing_by
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega

/-- Proof-only measure: `0` at a structural head, `1` otherwise. -/
def headFlagG : BC.Ty → Nat
  | .box _ | .tuple _ | .cons .. | .mutBorrow .. => 0
  | _ => 1

theorem headFlagG_of_structHead {τ : BC.Ty} (h : τ.StructHead) : headFlagG τ = 0 := by
  cases τ with
  | box _ => rfl
  | tuple _ => rfl
  | cons _ _ _ _ => rfl
  | mutBorrow _ _ _ => rfl
  | _ => exact absurd h id

theorem headFlagG_of_not_structHead {τ : BC.Ty} (h : ¬ τ.StructHead) : headFlagG τ = 1 := by
  cases τ with
  | box _ => exact absurd trivial h
  | tuple _ => exact absurd trivial h
  | cons _ _ _ _ => exact absurd trivial h
  | mutBorrow _ _ _ => exact absurd trivial h
  | lit _ | var _ | mutLoan _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _
  | resLoan _ _ _ _ _ | adt _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => rfl

theorem headFlagG_le (τ : BC.Ty) : headFlagG τ ≤ 1 := by
  by_cases h : τ.StructHead
  · rw [headFlagG_of_structHead h]
    exact Nat.zero_le _
  · rw [headFlagG_of_not_structHead h]

/-- **The generic peel along a structural path** (round 29). Let `σ ≤ U` (trans-free) with
    `U ∈ G` (`PeelGood`) and `σ` read `u` along a structural path `Q`. Then `u` is tied to some
    `V ∈ G`; or a node of `σ` on the path is forgettable; or a node of `σ` strictly above `u` is
    tied to an ADT type of the residue `R`. A Subtype-Cons-Adt tie whose ADT type has its field
    types in `G` is followed into the field (the constructor value's field is tied to the
    instantiated field type). Recursion on `2 |Q| + headFlagG U`. -/
theorem structPath_peelG {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ : LftCtx}
    {G R : BC.Ty → Prop} (hG : PeelGood D Δ Γ₁ G R) :
    ∀ (Q : BC.PathElems) {σ u U : BC.Ty} {Α : BC.LftSet}, BC.Ty.StructAt σ Q u →
      σ.WellFormed D Δ → BC.SubtypeTF D Δ Γ₁ Α σ U → G U →
      (∃ Α' V, BC.SubtypeTF D Δ Γ₁ Α' u V ∧ G V) ∨
      (∃ Q₁ Q₂ σ₁, Q = Q₁ ++ Q₂ ∧ BC.Ty.StructAt σ Q₁ σ₁ ∧
        ∃ Α₀ i₀, BC.Forgettable D Δ Γ₁ Α₀ i₀ σ₁) ∨
      ∃ Q₁ e Q₂ σ₁ Α' V, Q = Q₁ ++ e :: Q₂ ∧ BC.Ty.StructAt σ Q₁ σ₁ ∧
        BC.SubtypeTF D Δ Γ₁ Α' σ₁ V ∧ R V
  | Q, σ, u, U, Α, hst, hwσ, hTF, hg => by
    /- the step at a structurally headed `σ₁` tied to an ADT type `V ∈ G` along `e :: Q₂` -/
    have hadt : ∀ (σ₁ : BC.Ty) (e : BC.PathElem) (Q₂ : BC.PathElems) (Α' : BC.LftSet)
        (T : String) (αs : List (Option BC.LftVar)) (τs : List BC.Ty),
        BC.Ty.StructAt σ₁ (e :: Q₂) u → σ₁.WellFormed D Δ →
        BC.SubtypeTF D Δ Γ₁ Α' σ₁ (.adt T αs τs) → G (.adt T αs τs) →
        2 * Q₂.length + 1 < 2 * Q.length + headFlagG U →
        ((∃ Α' V, BC.SubtypeTF D Δ Γ₁ Α' u V ∧ G V) ∨
          (∃ Q₁ Q₃ σ₂, e :: Q₂ = Q₁ ++ Q₃ ∧ BC.Ty.StructAt σ₁ Q₁ σ₂ ∧
            ∃ Α₀ i₀, BC.Forgettable D Δ Γ₁ Α₀ i₀ σ₂) ∨
          ∃ Q₁ e' Q₃ σ₂ Α'' V, e :: Q₂ = Q₁ ++ e' :: Q₃ ∧ BC.Ty.StructAt σ₁ Q₁ σ₂ ∧
            BC.SubtypeTF D Δ Γ₁ Α'' σ₂ V ∧ R V) := by
      intro σ₁ e Q₂ Α' T αs τs hσ₁ hw₁ hV hgV hlt
      rcases hG.adt T αs τs hgV with hF | hR | hfields
      · exact .inr (.inl ⟨[], e :: Q₂, σ₁, rfl, .nil, forgettable_of_tie_e2 hV hF⟩)
      · exact .inr (.inr ⟨[], e, Q₂, σ₁, Α', _, rfl, .nil, hV, hR⟩)
      · obtain ⟨T', n, τs', υs, rfl⟩ := cons_of_structHead_adt (structHead_of_structAt_cons hσ₁) hV
        cases hV with
        | @consAdt _ _ _ _ _ T_d _ αs' _ _ _ τf₀ _ h0 h1 hd _ _ _ _ _ hex hτf hlenυ hfields' =>
            cases h0
            cases h1
            subst hτf
            cases hσ₁ with
            | @cons _ _ _ _ k υ _ _ hget hυ =>
                obtain ⟨hk, hυk⟩ := List.getElem?_eq_some_iff.mp hget
                have hk' := hlenυ ▸ hk
                have hτfk := List.getElem?_eq_getElem hk'
                have hsubk := hfields' k hk
                rw [hυk] at hsubk
                have hwυ : υ.WellFormed D Δ := (BC.Ty.StructAt.cons hget .nil).wellFormed hw₁
                rcases structPath_peelG hG Q₂ hυ hwυ hsubk
                    (hfields T_d n k _ αs' rfl hd hex hτfk) with
                  h | ⟨Q₁, Q₃, σ₂, hQ, hσ₂, hf⟩ | ⟨Q₁, e', Q₃, σ₂, Α'', V, hQ, hσ₂, hV', hR⟩
                · exact .inl h
                · exact .inr (.inl ⟨.field k :: Q₁, Q₃, σ₂, by simp [hQ],
                    .cons hget hσ₂, hf⟩)
                · exact .inr (.inr ⟨.field k :: Q₁, e', Q₃, σ₂, Α'', V, by simp [hQ],
                    .cons hget hσ₂, hV', hR⟩)
        | refl h0 | adt h0 | adtStructAdt _ h0 | literalValue h0 | symbolicElim h0
        | symbolicSubtype h0 | symbolicLeft h0 | ifThenElse h0 | shrBorrow h0 | mutLoan h0
        | shrLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0 | resBorrowLeft h0
        | shrLoanSubsumed h0 | mutLoanDeadLeft h0 | shrLoanDeadLeft h0 | adtStruct _ h0 | fnPtr h0 =>
            cases h0
        | mutBorrow _ h1 | box _ h1 | tuple _ h1 | cons _ h1 | bot _ h1
        | mutLoanRightForget _ h1 | mutLoanRight _ h1 | shrLoanRight _ h1 | resLoanRight h1
        | resBorrowRight h1 | mutBorrowDeadRight h1 | shrBorrowDeadRight h1 =>
            cases h1
    by_cases hU : U.StructHead
    · rcases BC.SubtypeTF.structPath_inv hst hwσ hTF with
        ⟨τu, hstτ, hsub, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn₁⟩ | hdr
      · exact .inl ⟨_, τu, hsub, hG.structAt hstτ hg⟩
      rotate_left
      · obtain ⟨Q₁, Q₂, α, τ_p, τ_c, Α', hQ, hσ₁, hf⟩ := DeadFormsImage.DeadRightAlong.forgettable hwσ hdr hTF
        exact .inr (.inl ⟨Q₁, .deref :: Q₂, _, hQ, hσ₁, ⟨Α', false, hf⟩⟩)
      · have hst' := hst
        rw [hQ] at hst'
        obtain ⟨σ₁, hσ₁, hσ₁'⟩ := BC.Ty.StructAt.split_arlShapes hst'
        have hQ₁ : Q₁ ≠ [] := by
          rintro rfl
          cases hst₁
          exact hn₁ hU
        have hlen : Q₂.length + 1 < Q.length := by
          rw [hQ]
          cases Q₁ with
          | nil => exact absurd rfl hQ₁
          | cons _ _ =>
              simp only [List.cons_append, List.length_cons, List.length_append]
              omega
        by_cases hdr₁ : BC.SubtypeTF.DeadRightAlong D Δ Γ₁ Α σ U Q₁
        · obtain ⟨Q₁', Q₂', α, τ_p, τ_c, Α', hQ₁', hσ₁', hf⟩ := DeadFormsImage.DeadRightAlong.forgettable hwσ hdr₁ hTF
          exact .inr (.inl ⟨Q₁', .deref :: Q₂' ++ e :: Q₂, _,
            by rw [hQ, hQ₁']; simp, hσ₁', ⟨Α', false, hf⟩⟩)
        have hTF₁ : ∃ Α₁, BC.SubtypeTF D Δ Γ₁ Α₁ σ₁ τ₁ := by
          rcases BC.SubtypeTF.structPath_inv hσ₁ hwσ hTF with
            ⟨τv, hstv, hsubv, -⟩ | ⟨Q₁', e', Q₂', τ₁', hQ', hst₁', hn₁'⟩ | hdr
          · cases hstv.det hst₁
            exact ⟨_, hsubv⟩
          · subst hQ'
            exact absurd (BC.Ty.StructAt.prefix_structHead hst₁ hst₁') hn₁'
          · exact absurd hdr hdr₁
        obtain ⟨Α₁, hTF₁⟩ := hTF₁
        have hw₁ := hσ₁.wellFormed hwσ
        have hflag := headFlagG_of_structHead hU
        rcases headInvG hG (structHead_of_structAt_cons hσ₁') τ₁ hTF₁ (hG.structAt hst₁ hg) with
          hk | ⟨Α', V, hV, hgV, hVh | ⟨T, αs, τs, rfl⟩⟩
        · exact .inr (.inl ⟨Q₁, e :: Q₂, σ₁, hQ, hσ₁, hk⟩)
        · have hflagV := headFlagG_of_structHead hVh
          rcases structPath_peelG hG (e :: Q₂) hσ₁' hw₁ hV hgV with
            h | ⟨Q₃, Q₄, σ₂, hQ', hσ₂, hf⟩ | ⟨Q₃, e', Q₄, σ₂, Α'', V', hQ', hσ₂, hV', hR⟩
          · exact .inl h
          · exact .inr (.inl ⟨Q₁ ++ Q₃, Q₄, σ₂, by rw [hQ, hQ', List.append_assoc],
              structAt_append_e2 hσ₁ hσ₂, hf⟩)
          · exact .inr (.inr ⟨Q₁ ++ Q₃, e', Q₄, σ₂, Α'', V',
              by rw [hQ, hQ', List.append_assoc], structAt_append_e2 hσ₁ hσ₂, hV', hR⟩)
        · rcases hadt σ₁ e Q₂ Α' T αs τs hσ₁' hw₁ hV hgV (by omega) with
            h | ⟨Q₃, Q₄, σ₂, hQ', hσ₂, hf⟩ | ⟨Q₃, e', Q₄, σ₂, Α'', V', hQ', hσ₂, hV', hR⟩
          · exact .inl h
          · exact .inr (.inl ⟨Q₁ ++ Q₃, Q₄, σ₂, by rw [hQ, hQ', List.append_assoc],
              structAt_append_e2 hσ₁ hσ₂, hf⟩)
          · exact .inr (.inr ⟨Q₁ ++ Q₃, e', Q₄, σ₂, Α'', V',
              by rw [hQ, hQ', List.append_assoc], structAt_append_e2 hσ₁ hσ₂, hV', hR⟩)
    · by_cases hQn : Q = []
      · subst hQn
        cases hst
        exact .inl ⟨Α, U, hTF, hg⟩
      · obtain ⟨e, Q', hQe⟩ := List.exists_cons_of_ne_nil hQn
        have hst' := hst
        rw [hQe] at hst'
        have hflag : headFlagG U = 1 := headFlagG_of_not_structHead hU
        rcases headInvG hG (structHead_of_structAt_cons hst') U hTF hg with
          hk | ⟨Α', V, hV, hgV, hVh | ⟨T, αs, τs, rfl⟩⟩
        · exact .inr (.inl ⟨[], Q, σ, rfl, .nil, hk⟩)
        · have hflagV := headFlagG_of_structHead hVh
          exact structPath_peelG hG Q hst hwσ hV hgV
        · rcases hadt σ e Q' Α' T αs τs hst' hwσ hV hgV (by
              rw [hQe, hflag]
              simp only [List.length_cons]
              omega) with
            h | ⟨Q₃, Q₄, σ₂, hQ', hσ₂, hf⟩ | ⟨Q₃, e', Q₄, σ₂, Α'', V', hQ', hσ₂, hV', hR⟩
          · exact .inl h
          · exact .inr (.inl ⟨Q₃, Q₄, σ₂, hQe.trans hQ', hσ₂, hf⟩)
          · exact .inr (.inr ⟨Q₃, e', Q₄, σ₂, Α'', V', hQe.trans hQ', hσ₂, hV', hR⟩)
termination_by Q _ _ U => 2 * Q.length + headFlagG U
decreasing_by
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (headFlagG_le _) _) hlt
  · rw [hflag, hflagV]
    simp only [List.length_cons]
    omega
  · rw [hflag, hflagV]
    omega

/-- **The final node of a generic peel**: the image `&∅ mut (P₀ | C₀)` of a dead plain mutable
    borrow tied to `V ∈ G` has its form in `Γ₁` (the `…-Right` rules peeled once more,
    `headInvG`; Subtype-Bot / -RightForget's `Forgettable` read at the image; otherwise
    Subtype-MutableBorrow congruence or Subtype-Refl with `G`'s good header `hdead`). -/
theorem mirror_nodeG {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ : LftCtx} {G R : BC.Ty → Prop}
    (hG : PeelGood D Δ Γ₁ G R)
    (hdead : ∀ β P C, G (.mutBorrow (BC.LftVar.ofOpt β) P C) → BC.LftDead Γ₁ β →
      BC.Subtype D Δ Γ₁ ∅ C P)
    (hD : D.WellFormed) {P₀ C₀ V : BC.Ty} {Α : BC.LftSet}
    (hw : (BC.Ty.mutBorrow none P₀ C₀).WellFormed D Δ)
    (hV : BC.SubtypeTF D Δ Γ₁ Α (.mutBorrow none P₀ C₀) V) (hg : G V) :
    BC.Subtype D Δ Γ₁ ∅ C₀ P₀ := by
  rcases headInvG hG (σ := .mutBorrow none P₀ C₀) trivial V hV hg with
    ⟨Α₀, i₀, hf⟩ | ⟨Α', V', hV', hgV', hV'h | ⟨T, αs, τs, rfl⟩⟩
  · have h := BC.Forgettable.forgetAt_kill hD .nil rfl hw hf
    simpa [BC.LftVar.toFree?, BC.LftCtx.killOpt] using h
  · rcases DeadFormsImage.mirror_node hD hw (τ := V') (Q := []) .nil
        (fun β P C he hβ => hdead β P C (he ▸ hgV') hβ) hV' with h | ⟨Q₁, Q₂, τ₁, hQ, hst₁, hn₁, -⟩
    · exact h
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hQ.symm
      cases hst₁
      exact absurd hV'h hn₁
  · exact absurd hV' (by
      intro h
      cases h with
      | refl h0 => cases h0
      | _ => simp_all)

end BorrowCheck.LLBCA.PinnedFormSteps

namespace BorrowCheck.LLBCA.PinnedFormSteps

open BorrowCheck BorrowCheck.LLBCA
open BorrowCheck.BC (LftCtx)
open BorrowCheck.LLBCA.DeadFormsImage (MirrorResidue)

/-! ### Field types of a non-pending endable ADT type (round 29) -/

/-- The lifetime instantiation of the fields of an existential-free constructor of `T_d` at the
    lifetime arguments `αs` (that of `BC.TypeDecl.fieldTypes … []`). -/
def fieldL (T_d : BC.TypeDecl) (αs : List (Option Lifetime)) : List (Option BC.LftVar) :=
  (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ []).map BC.LftVar.ofOpt

/-- At an existential-free constructor, the base instantiation of a declared field type (at the
    constructor's binders, `fieldL`) is upstream's (at the declaration's binders). -/
theorem substDecl_ctorBinders_fieldL {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} (hex : T_d.ctorExists n = []) {f : BC.Ty} (hf : f ∈ (T_d.ctor n).types) :
    BC.Ty.substDecl (T_d.ctorBinders n) (fieldL T_d αs) τs f =
      BC.Ty.substDecl T_d (αs.map BC.LftVar.ofOpt) τs f := by
  have h := (BC.TypeDecl.fieldTypesExists_eq_substDecl T_d n αs τs []).symm.trans
    ((BC.TypeDecl.fieldTypes_of_ctorExists_nil hex αs τs []).trans
      (BC.TypeDecl.fieldTypes_eq_substDecl T_d n αs τs))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hi' := congrArg (fun l => l[i]?) h
  simpa [fieldL, List.getElem?_map, List.getElem?_eq_getElem hi] using hi'

/-- The ADT side of `FieldGood.decl`: `T<αs, τs>` well formed, endable in `Γ'`, **non-pending**,
    naming no hidden lifetime of `Ω`, and its constructor `n` existential-free. -/
structure FieldDecl (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' : LftCtx) (Ω : Env) (T : String)
    (T_d : BC.TypeDecl) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty) : Prop where
  hd : D.HasTypeDecl T T_d
  hn : n < T_d.constructors.length
  hex : T_d.ctorExists n = []
  hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC
  he : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).Endable D Δ.toBC Γ'
  hnp : ¬ BC.AdtLftPending Γ' αs
  hhf : ∀ z ∈ Ω.hidden, z ∉ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes

/-- **The target types of the peel inside field types** (round 29): endable in `Γ'` (well formed,
    hidden-free), or the instantiation `g.substDecl` of a node `g` of a declared field of an
    existential-free constructor of a non-pending endable ADT type (`FieldDecl`), `g` carrying
    the head of the declaration's `Forgettable` (WfForgettable, `BC.ForgetHead`), well formed,
    with no empty lifetime outside its layout annotations (`Ty.eraseLayout`) and only bound
    lifetimes outside them (`Ty.lifetimes`; merge with `main`: `TypeDecl.Consistent` bounds only
    these, a layout annotation may name an unbound lifetime, instantiated by `∅`). A declared
    node's regions are lifetime arguments, none dead; a type variable it reaches is
    forget-selected, so its argument is endable (Endable-Adt). -/
inductive FieldGood (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' : LftCtx) (Ω : Env) : BC.Ty → Prop
  | endable {τ : BC.Ty} : τ.Endable D Δ.toBC Γ' → τ.WellFormed D Δ.toBC →
      (∀ z ∈ Ω.hidden, z ∉ τ.lifetimes) → FieldGood D Δ Γ' Ω τ
  | decl {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
      {τs : List BC.Ty} {g : BC.Ty} {K : LftCtx} {i : Bool} {Α : BC.LftSet} :
      FieldDecl D Δ Γ' Ω T T_d n αs τs → BC.ForgetHead D T_d.tyVarCtx K i Α g →
      g.WellFormed D T_d.tyVarCtx → g.eraseLayout.noEmptyLifetime →
      g.lifetimes ⊆ T_d.boundLifetimes ∪ (T_d.ctor n).exists.toFinset →
      FieldGood D Δ Γ' Ω (g.substDecl (T_d.ctorBinders n) (fieldL T_d αs) τs)

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}

/-- A forget-selected type variable of the declaration is instantiated by an endable,
    well-formed, hidden-free argument (Endable-Adt). -/
theorem FieldDecl.arg (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} (hF : FieldDecl D Δ Γ' Ω T T_d n αs τs)
    {a : String} (ha : BC.TyVarForget T_d.tyVarCtx a) :
    (((T_d.ctorBinders n).tyArg τs a).getD (.var a)).Endable D Δ.toBC Γ' ∧
      (((T_d.ctorBinders n).tyArg τs a).getD (.var a)).WellFormed D Δ.toBC ∧
      ∀ z ∈ Ω.hidden, z ∉ (((T_d.ctorBinders n).tyArg τs a).getD (.var a)).lifetimes := by
  obtain ⟨T_d', hd', hcase⟩ := BC.Ty.Endable_adt.mp hF.he
  obtain rfl := hF.hd.unique hd'
  rw [if_neg hF.hnp] at hcase
  obtain ⟨⟨T_d'', hd'', -, hlenτ⟩, hτsw, -⟩ := BC.Ty.WellFormed.adt_iff.mp hF.hw
  obtain rfl := hF.hd.unique hd''
  have hcons := (hD.typeDecl hF.hd).1
  have hea := BC.Ty.Endable.tyArg hcons.2.2.2.2.2.1 hlenτ hcase ha
  have ha' := ha
  simp only [BC.TyVarForget, BC.TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha'
  obtain ⟨j, hj, -, heq⟩ := ha'
  simp only [BC.TyVarConstraint.mk.injEq, and_true] at heq
  have hjτ : j < τs.length := by omega
  have harg : (T_d.tyArg τs a).getD (.var a) = τs[j] := by
    subst heq
    rw [BC.TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj, List.getElem?_eq_getElem hjτ,
      Option.getD_some]
  refine ⟨hea, ?_, fun z hz hl => ?_⟩
  · change ((T_d.tyArg τs a).getD (.var a)).WellFormed D Δ.toBC
    rw [harg]
    exact hτsw _ (List.getElem_mem hjτ)
  · change z ∈ ((T_d.tyArg τs a).getD (.var a)).lifetimes at hl
    rw [harg] at hl
    apply hF.hhf z hz
    simp only [BC.Ty.lifetimes, Finset.mem_union]
    exact .inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τs[j], List.getElem_mem hjτ, hl⟩))

/-- A `FieldGood` type is endable, or a declared node that is no type variable. -/
theorem FieldGood.view (hD : D.WellFormed) {τ : BC.Ty} (h : FieldGood D Δ Γ' Ω τ) :
    (τ.Endable D Δ.toBC Γ' ∧ τ.WellFormed D Δ.toBC ∧ ∀ z ∈ Ω.hidden, z ∉ τ.lifetimes) ∨
      ∃ (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs : List (Option Lifetime))
        (τs : List BC.Ty) (g : BC.Ty) (K : LftCtx) (i : Bool) (Α : BC.LftSet),
        FieldDecl D Δ Γ' Ω T T_d n αs τs ∧ BC.ForgetHead D T_d.tyVarCtx K i Α g ∧
        g.WellFormed D T_d.tyVarCtx ∧ g.eraseLayout.noEmptyLifetime ∧
        g.lifetimes ⊆ T_d.boundLifetimes ∪ (T_d.ctor n).exists.toFinset ∧
        (∀ a, g ≠ .var a) ∧ τ = g.substDecl (T_d.ctorBinders n) (fieldL T_d αs) τs := by
  cases h with
  | endable he hw hf => exact .inl ⟨he, hw, hf⟩
  | @decl T T_d n αs τs g K i Α hF hfh hgw hne hsub =>
      by_cases hv : ∃ a, g = .var a
      · obtain ⟨a, rfl⟩ := hv
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.substDecl]
        exact .inl (hF.arg hD hfh)
      · exact .inr ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub,
          fun a ha => hv ⟨a, ha⟩, rfl⟩

theorem FieldGood.box (hD : D.WellFormed) {τ : BC.Ty} (h : FieldGood D Δ Γ' Ω (.box τ)) :
    FieldGood D Δ Γ' Ω τ := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.Ty.Endable_box.mp he) (BC.Ty.WellFormed.box_iff.mp hw)
      (fun z hz hl => hf z hz (by simpa only [BC.Ty.lifetimes] using hl))
  · cases g with
    | box g' =>
        simp only [BC.Ty.substDecl, BC.Ty.box.injEq] at heq
        subst heq
        simp only [BC.ForgetHead] at hfh
        have hgw' := BC.Ty.WellFormed.box_iff.mp hgw
        exact .decl hF (hfh.forgetHead hD hgw') hgw'
          (by simpa only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] using hne)
          (fun x hx => hsub (by simpa only [BC.Ty.lifetimes] using hx))
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGood.tuple (hD : D.WellFormed) {τs' : List BC.Ty} {τ : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.tuple τs')) (hmem : τ ∈ τs') : FieldGood D Δ Γ' Ω τ := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · refine .endable (BC.Ty.Endable_tuple.mp he _ hmem) (BC.Ty.WellFormed.tuple_iff.mp hw _ hmem)
      (fun z hz hl => hf z hz ?_)
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, hmem, hl⟩)
  · cases g with
    | tuple gs =>
        simp only [BC.Ty.substDecl, BC.Ty.tuple.injEq] at heq
        subst heq
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hmem
        simp only [BC.ForgetHead] at hfh
        have hgw' := BC.Ty.WellFormed.tuple_iff.mp hgw _ hg'
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hF ((hfh _ hg').forgetHead hD hgw') hgw' (hne _ (List.mem_map_of_mem hg'))
          (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes]
        exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨g', hg', hx⟩)
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGood.cons (hD : D.WellFormed) {T' : String} {m : Nat} {ts υs : List BC.Ty}
    {υ : BC.Ty} (h : FieldGood D Δ Γ' Ω (.cons T' m ts υs)) (hmem : υ ∈ υs) :
    FieldGood D Δ Γ' Ω υ := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · refine .endable (BC.Ty.Endable_cons.mp he _ hmem)
      ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (fun z hz hl => hf z hz ?_)
    simp only [BC.Ty.lifetimes]
    exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, hmem, hl⟩)
  · cases g with
    | cons U k gs ws =>
        simp only [BC.Ty.substDecl, BC.Ty.cons.injEq] at heq
        obtain ⟨-, -, -, rfl⟩ := heq
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hmem
        simp only [BC.ForgetHead] at hfh
        have hgw' := (BC.Ty.WellFormed.cons_iff.mp hgw).2.2 _ hg'
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hF ((hfh _ hg').forgetHead hD hgw') hgw' (hne.2 _ (List.mem_map_of_mem hg'))
          (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes]
        exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨g', hg', hx⟩)
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGood.mutBorrow (hD : D.WellFormed) {β : Option BC.LftVar} {P C : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.mutBorrow β P C)) : FieldGood D Δ Γ' Ω C := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · refine .endable ?_ (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 (fun z hz hl => hf z hz ?_)
    · cases he with
      | mutBorrow heq _ hc =>
          injection heq with _ _ h3
          subst h3
          exact hc
      | _ => cases ‹_ = _›
    · simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hl
  · cases g with
    | mutBorrow β_d p c =>
        simp only [BC.Ty.substDecl, BC.Ty.mutBorrow.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        have hgw' := (BC.Ty.WellFormed.mutBorrow_iff.mp hgw).2.2.1
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hF (hfh.2.forgetHead hD hgw') hgw' hne.2.2 (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGood.mutLoan (hD : D.WellFormed) {β : Option BC.LftVar} {t : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.mutLoan β t)) : FieldGood D Δ Γ' Ω t := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_mutLoan_inner he)
      (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_mutLoan_inner hl))
  · cases g with
    | mutLoan β_d t_d =>
        simp only [BC.Ty.substDecl, BC.Ty.mutLoan.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hF hfh.2.2 (BC.Ty.WellFormed.mutLoan_iff.mp hgw).1 hne.2
          (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGood.shrLoan (hD : D.WellFormed) {β : Option BC.LftVar} {t : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.shrLoan β t)) : FieldGood D Δ Γ' Ω t := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_shrLoan_inner he)
      (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_shrLoan_inner hl))
  · cases g with
    | shrLoan β_d t_d =>
        simp only [BC.Ty.substDecl, BC.Ty.shrLoan.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        refine .decl hF hfh.2.2 (BC.Ty.WellFormed.shrLoan_iff.mp hgw).1 hne.2
          (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGood.resLoan (hD : D.WellFormed) {a b : Option BC.LftVar} {p c f : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.resLoan a p c b f)) : FieldGood D Δ Γ' Ω (.mutLoan b f) := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_resLoan_inner he).2
      (BC.SubtypeInvNodes.wf_resLoan_future hw)
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_resLoan_future hl))
  · cases g with
    | resLoan α_d p_d c_d β_d f_d =>
        simp only [BC.Ty.substDecl, BC.Ty.resLoan.injEq] at heq
        obtain ⟨-, -, -, rfl, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        have hfh' : BC.ForgetHead D T_d.tyVarCtx K i Α (.mutLoan β_d f_d) := by
          simp only [BC.ForgetHead]
          exact hfh.2
        have h' := FieldGood.decl (g := .mutLoan β_d f_d) hF hfh'
          (BC.SubtypeInvNodes.wf_resLoan_future hgw)
          (by simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2.2⟩)
          (fun x hx => hsub (by
            simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
            rcases hx with hx | hx
            · exact .inl (.inr hx)
            · exact .inr hx))
        simp only [BC.Ty.substDecl] at h'
        exact h'
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

theorem FieldGood.resBorrow (hD : D.WellFormed) {a b : Option BC.LftVar} {p f : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.resBorrow a p b f)) : FieldGood D Δ Γ' Ω (.mutBorrow b f p) := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · exact .endable (BC.SubtypeInvNodes.endable_resBorrow_inner he)
      (BC.SubtypeInvNodes.wf_resBorrow_mutBorrow hw)
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_resBorrow_mutBorrow hl))
  · cases g with
    | resBorrow α_d p_d β_d f_d =>
        simp only [BC.Ty.substDecl, BC.Ty.resBorrow.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        have hfh' : BC.ForgetHead D T_d.tyVarCtx K i Α (.mutBorrow β_d f_d p_d) := by
          simp only [BC.ForgetHead]
          exact hfh
        have h' := FieldGood.decl (g := .mutBorrow β_d f_d p_d) hF hfh'
          (BC.SubtypeInvNodes.wf_resBorrow_mutBorrow hgw)
          (by simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩)
          (fun x hx => hsub (by
            simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
            rcases hx with (hx | hx) | hx
            · exact .inl (.inr hx)
            · exact .inr hx
            · exact .inl (.inl (.inr hx))))
        simp only [BC.Ty.substDecl] at h'
        exact h'
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

/-- The branches of a conditional `FieldGood` type are `FieldGood` (round 33, for `nodeInvG`). -/
theorem FieldGood.ifThenElse (hD : D.WellFormed) {s : SymbolicId} {t₀ t₁ : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.ifThenElse s t₀ t₁)) :
    FieldGood D Δ Γ' Ω t₀ ∧ FieldGood D Δ Γ' Ω t₁ := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
    obtain ⟨he₀, he₁⟩ := BC.SubtypeInvNodes.endable_ifThenElse_inner he
    exact ⟨.endable he₀ hw₀
        (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_ifThenElse_left hl)),
      .endable he₁ hw₁
        (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_ifThenElse_right hl))⟩
  · cases g with
    | ifThenElse s_d g₀ g₁ =>
        simp only [BC.Ty.substDecl, BC.Ty.ifThenElse.injEq] at heq
        obtain ⟨-, rfl, rfl⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        obtain ⟨-, hgw₀, hgw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hgw
        refine ⟨.decl hF (hfh.1.forgetHead hD hgw₀) hgw₀ hne.1 (fun x hx => hsub ?_),
          .decl hF (hfh.2.forgetHead hD hgw₁) hgw₁ hne.2 (fun x hx => hsub ?_)⟩
        · simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inl hx
        · simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inr hx
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

/-- The content type of a reserved-loan `FieldGood` type is `FieldGood` (round 33, for
    `nodeInvG`). -/
theorem FieldGood.resLoanContent (hD : D.WellFormed) {a b : Option BC.LftVar}
    {p c f : BC.Ty} (h : FieldGood D Δ Γ' Ω (.resLoan a p c b f)) : FieldGood D Δ Γ' Ω c := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨-, -, -, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
    exact .endable (BC.SubtypeInvNodes.endable_resLoan_inner he).1 hwc
      (fun z hz hl => hf z hz (BC.SubtypeInvNodes.lifetimes_resLoan_content hl))
  · cases g with
    | resLoan α_d p_d c_d β_d f_d =>
        simp only [BC.Ty.substDecl, BC.Ty.resLoan.injEq] at heq
        obtain ⟨-, -, rfl, -, -⟩ := heq
        simp only [BC.ForgetHead] at hfh
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        obtain ⟨-, -, -, hgwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hgw
        refine .decl hF (hfh.1.2.forgetHead hD hgwc) hgwc hne.2.2.2.1 (fun x hx => hsub ?_)
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inl (.inl (.inr hx))
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

/-- A dead mutable-borrow type of a `FieldGood` type has a good header in `Γ'^Ω`: an endable one by
    Endable-MutableBorrow's dead clause, lifted (`Env.hCP_lift_nl`); a declared one has a lifetime
    argument as its region, none dead (the ADT type is not pending). -/
theorem FieldGood.dead (hD : D.WellFormed) (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live)
    {β : Option Lifetime} {P C : BC.Ty}
    (h : FieldGood D Δ Γ' Ω (.mutBorrow (BC.LftVar.ofOpt β) P C))
    (hβ : BC.LftDead (Env.hctx Γ' Ω) β) : BC.Subtype D Δ.toBC (Env.hctx Γ' Ω) ∅ C P := by
  have hβ' : BC.LftDead Γ' β := by
    cases hβ with
    | emptyDead h => exact .emptyDead h
    | dead hα_eq hn' => exact .dead hα_eq fun hl => hn' (Finset.mem_union_left _ hl)
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · obtain ⟨-, hPw, hCw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hw
    have hCP := (BC.Ty.Endable_mutBorrow.mp he).1 hβ'
    exact Env.hCP_lift_nl hD hX hCw.toL (hCw.closed _) hPw.toL (hPw.closed _)
      (fun z hz hl => hf z hz (by
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hl))
      (fun z hz hl => hf z hz (by
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inl (.inr hl)))
      (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) hCP
  · exfalso
    cases g with
    | mutBorrow β_d p c =>
        simp only [BC.Ty.substDecl, BC.Ty.mutBorrow.injEq] at heq
        obtain ⟨hβd, -, -⟩ := heq
        have hβd := hβd.symm
        have hcons := (hD.typeDecl hF.hd).1
        have hctor : T_d.ctor n ∈ T_d.constructors := BC.TypeDecl.ctor_mem hF.hn
        obtain ⟨⟨T_d'', hd'', hlenα, -⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hF.hw
        obtain rfl := hF.hd.unique hd''
        simp only [List.length_map] at hlenα
        simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
        rcases β_d with _ | ⟨a | b⟩
        · exact hne.1 rfl
        · have hall : a ∈ T_d.boundLifetimes ∪ (T_d.ctor n).exists.toFinset := hsub (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inl (.inl (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
          have hmemB : a ∈ (T_d.ctorBinders n).lifetimes.map BC.LftBinder.name := by
            simp only [BC.TypeDecl.ctorBinders, List.map_append, List.map_map, List.mem_append]
            rcases Finset.mem_union.mp hall with h | h
            · exact .inl (by simpa [BC.TypeDecl.boundLifetimes] using h)
            · exact .inr (by simpa [BC.TypeDecl.ctorExists, Function.comp_def] using h)
          obtain ⟨l, hl, hla⟩ := List.getElem_of_mem hmemB
          simp only [List.getElem_map] at hla
          have hl' : l < (T_d.ctorBinders n).lifetimes.length := by simpa using hl
          simp only [BC.TypeDecl.substLftVar, fieldL] at hβd
          rw [← hla, BC.TypeDecl.lftArg_getElem
            (BC.TypeDecl.ctorBinders_lifetimes_nodup hcons hF.hn) hl'] at hβd
          have hlen : (T_d.ctorBinders n).lifetimes.length = T_d.lifetimes.length := by
            simp [BC.TypeDecl.ctorBinders, hF.hex]
          have hlp : l < T_d.lifetimes.length := by omega
          have hlα : l < αs.length := by omega
          rw [List.getElem?_map, List.getElem?_append_left (by simpa using hlp),
            List.getElem?_mapIdx, List.getElem?_eq_getElem hlp] at hβd
          simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hlα,
            BC.LftVar.ofOpt_inj] at hβd
          subst hβd
          exact hF.hnp ⟨l, hlα, hβ'⟩
        · simp only [BC.TypeDecl.substLftVar] at hβd
          cases β with
          | none => simp [BC.LftVar.ofOpt] at hβd
          | some x => simp [BC.LftVar.ofOpt] at hβd
    | var a => exact hv a rfl
    | _ => simp [BC.Ty.substDecl] at heq

/-- Erasing the layout annotations is idempotent. -/
theorem eraseLayout_eraseLayout_m1w4 (τ : BC.Ty) : τ.eraseLayout.eraseLayout = τ.eraseLayout := by
  have hl : ∀ vs : List BC.Ty, (∀ v ∈ vs, v.eraseLayout.eraseLayout = v.eraseLayout) →
      (vs.map BC.Ty.eraseLayout).map BC.Ty.eraseLayout = vs.map BC.Ty.eraseLayout :=
    fun vs ih => by
      rw [List.map_map]
      exact List.map_congr_left fun v hv => ih v hv
  induction τ using BC.Ty.induct with
  | lit | var | symbolic | bot => simp only [BC.Ty.eraseLayout]
  | tuple vs ih => simp only [BC.Ty.eraseLayout, hl vs ih]
  | mutBorrow α p c ihp ihc => simp only [BC.Ty.eraseLayout, ihp, ihc]
  | shrBorrow α τ ih => simp only [BC.Ty.eraseLayout, ih]
  | mutLoan α τ ih => simp only [BC.Ty.eraseLayout, ih]
  | shrLoan α τ ih => simp only [BC.Ty.eraseLayout, ih]
  | resLoan α p c β f ihp ihc ihf => simp only [BC.Ty.eraseLayout, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [BC.Ty.eraseLayout, ihp, ihf]
  | box τ ih => simp only [BC.Ty.eraseLayout, ih]
  | adt T αs vs ih => simp only [BC.Ty.eraseLayout, hl vs ih]
  | cons T n vs ws _ ihw => simp only [BC.Ty.eraseLayout, hl ws ihw]
  | fnPtr n C vs τ ihv ih => simp only [BC.Ty.eraseLayout, hl vs ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [BC.Ty.eraseLayout, ih₀, ih₁]

/-- **A declared ADT node of a field type** (round 30): an instantiated field type of an
    existential-free constructor of the instantiation of a declared ADT node `U<L₂, τs₂>` of a
    `FieldGood.decl` type is `FieldGood`. It is the instantiation of the field type of `U` at
    `L₂, τs₂` (`TypeDecl.fieldTypes_substDecl_getElem`), a type of the outer declaration that
    carries its `Forgettable` (`BC.ForgetHead` of an ADT node). -/
theorem FieldGood.declAdt_field (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {K : LftCtx} {i : Bool} {Α : BC.LftSet}
    {U : String} {L₂ : List (Option BC.LftVar)} {τs₂ : List BC.Ty}
    (hF : FieldDecl D Δ Γ' Ω T T_d n αs τs)
    (hfh : BC.ForgetHead D T_d.tyVarCtx K i Α (.adt U L₂ τs₂))
    (hgw : (BC.Ty.adt U L₂ τs₂).WellFormed D T_d.tyVarCtx)
    (hne : (BC.Ty.adt U L₂ τs₂).eraseLayout.noEmptyLifetime)
    (hsub : (BC.Ty.adt U L₂ τs₂).lifetimes ⊆
      T_d.boundLifetimes ∪ (T_d.ctor n).exists.toFinset)
    {U_d : BC.TypeDecl} {n' k : Nat} {τf : BC.Ty} {αs' : List (Option Lifetime)}
    (hαs : L₂.map (BC.TypeDecl.substLftVar (T_d.ctorBinders n) (fieldL T_d αs)) =
      αs'.map BC.LftVar.ofOpt)
    (hd : D.HasTypeDecl U U_d) (hex : U_d.ctorExists n' = [])
    (hτf : (U_d.fieldTypes n' αs'
      (τs₂.map (BC.Ty.substDecl (T_d.ctorBinders n) (fieldL T_d αs) τs)))[k]? = some τf) :
    FieldGood D Δ Γ' Ω τf := by
  obtain ⟨⟨U_d', hd', hlenα, hlenτ⟩, hτsw, hcl⟩ := BC.Ty.WellFormed.adt_iff.mp hgw
  obtain rfl := hd.unique hd'
  simp only [BC.Ty.eraseLayout, BC.Ty.noEmptyLifetime] at hne
  obtain ⟨βs, rfl⟩ : ∃ βs : List (Option Lifetime), L₂ = βs.map BC.LftVar.ofOpt :=
    ⟨_, (BC.LftVar.map_ofOpt_toFree?_of_closed hcl).symm⟩
  have hαs' : αs' = βs.map (fun b => b.bind ((T_d.ctorBinders n).lftArg
      (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ []))) := by
    apply List.map_injective_iff.mpr (fun x y h => BC.LftVar.ofOpt_inj.mp h)
    rw [← hαs, List.map_map, List.map_map, fieldL, BC.TypeDecl.substLftVar_ofOpt_fun]
    refine List.map_congr_left fun b _ => ?_
    rcases b with _ | b
    · rfl
    · rfl
  subst hαs'
  have hlenk : k < (U_d.fieldTypes n' βs τs₂).length := by
    have := (List.getElem?_eq_some_iff.mp hτf).1
    simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, List.length_map] using this
  have hcomm := BC.TypeDecl.fieldTypes_substDecl_getElem (T_d := T_d.ctorBinders n)
    (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ []) (τs := τs) hD hd
    (le_of_eq hlenτ) hlenk
  obtain ⟨hk₁, hτf'⟩ := List.getElem?_eq_some_iff.mp hτf
  have hfx : U_d.fieldTypesExists n' ((βs.map BC.LftVar.ofOpt).map BC.LftVar.toFree?) τs₂ [] =
      U_d.fieldTypes n' βs τs₂ := by
    simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']
    exact BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ _
  have hfmem : (U_d.fieldTypes n' βs τs₂)[k] ∈
      U_d.fieldTypesExists n' ((βs.map BC.LftVar.ofOpt).map BC.LftVar.toFree?) τs₂ [] :=
    by rw [hfx]; exact List.getElem_mem hlenk
  have hgw' : ((U_d.fieldTypes n' βs τs₂)[k]).WellFormed D T_d.tyVarCtx := by
    have h := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (Δ := T_d.tyVarCtx) (n := n')
      (αs := βs) (γs := []) hD hd hlenτ hτsw k
      (by rwa [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex])
    simpa only [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] using h
  /- no empty lifetime outside the layout annotations: upstream's
     `fieldTypes_noEmptyLifetime_eraseLayout` at the erased type arguments, which give the same
     erasure (`Ty.eraseLayout_substDecl_congr`) -/
  have hne' : ((U_d.fieldTypes n' βs τs₂)[k]).eraseLayout.noEmptyLifetime := by
    have hk₂ : k < (U_d.fieldTypes n' βs (τs₂.map BC.Ty.eraseLayout)).length := by
      simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hlenk
    have h := BC.TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout hD hd (by simpa using hlenα)
      (fun β hβ hβn => hne.1 _ (List.mem_map_of_mem hβ) (by rw [hβn]; rfl)) hne.2 hex
      (List.getElem_mem hk₂)
    have heq : ((U_d.fieldTypes n' βs τs₂)[k]).eraseLayout =
        ((U_d.fieldTypes n' βs (τs₂.map BC.Ty.eraseLayout))[k]).eraseLayout := by
      simp only [BC.TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
      exact BC.Ty.eraseLayout_substDecl_congr _ _ _ _ _
        (by rw [List.map_map]; exact List.map_congr_left fun v _ =>
          (eraseLayout_eraseLayout_m1w4 v).symm)
    rw [heq]
    exact h
  have h := FieldGood.decl hF ((hfh U_d hd n' [] _ hfmem).forgetHead hD hgw') hgw' hne'
    (fun x hx => ?_)
  · subst hτf'
    unfold fieldL at h ⊢
    exact cast (congrArg (FieldGood D Δ Γ' Ω) hcomm) h
  · by_contra hxn
    have hmemA : x ∉ (BC.Ty.adt U (βs.map BC.LftVar.ofOpt) τs₂).lifetimes :=
      fun hy => hxn (hsub hy)
    simp only [BC.TypeDecl.fieldTypes_eq_substDecl, List.getElem_map] at hx
    refine BC.Ty.not_mem_lifetimes_substDecl _ (fun α hα hxα => ?_) (fun v hv hxv => ?_) hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hα
      have hox : o = some x := by
        simpa [BC.LftVar.freeLifetimes, BC.LftVar.toFree?_ofOpt] using hxα
      subst hox
      apply hmemA
      simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      exact .inl ⟨_, List.mem_map_of_mem ho, by simp [BC.LftVar.toFree?, BC.LftVar.ofOpt]⟩
    · apply hmemA
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨v, hv, hxv⟩))

/-- An ADT type of `FieldGood`: forgettable in `Γ'^Ω` (pending in `Γ'`: Endable-Adt-Pending, moved
    by `BC.Forgettable.hctx_hidden`), or its existential-free field types are `FieldGood`: those of
    an endable non-pending one are `decl` nodes, and those of a declared ADT node are again
    `decl` nodes of the same declaration (`FieldGood.declAdt_field`, round 30). -/
theorem FieldGood.adt (hD : D.WellFormed) {T₀ : String} {αs₀ : List (Option BC.LftVar)}
    {τs₀ : List BC.Ty} (h : FieldGood D Δ Γ' Ω (.adt T₀ αs₀ τs₀)) :
    BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) ∅ false (.adt T₀ αs₀ τs₀) ∨
      ∀ (T_d : BC.TypeDecl) (n k : Nat) (τf : BC.Ty) (αs' : List (Option Lifetime)),
        αs₀ = αs'.map BC.LftVar.ofOpt → D.HasTypeDecl T₀ T_d → T_d.ctorExists n = [] →
        (T_d.fieldTypes n αs' τs₀)[k]? = some τf → FieldGood D Δ Γ' Ω τf := by
  rcases h.view hD with ⟨he, hw, hf⟩ | ⟨T, T_d, n, αs, τs, g, K, i, Α, hF, hfh, hgw, hne, hsub, hv, heq⟩
  · cases he with
    | adtPending h0 hd hp hfg =>
        cases h0
        exact .inl (BC.Forgettable.hctx_hidden (Ω := Ω) hD hf hw.toL (hw.closed _) hfg)
    | adt h0 hd hnp hargs =>
        cases h0
        refine .inr fun T_d n k τf αs' hαs hd' hex hτf => ?_
        obtain rfl := hd'.unique hd
        have hαs' := (List.map_injective_iff.mpr (fun x y h => BC.LftVar.ofOpt_inj.mp h) hαs).symm
        subst hαs'
        have hcons := (hD.typeDecl hd).1
        have hτf' := hτf
        simp only [BC.TypeDecl.fieldTypes_eq_substDecl, List.getElem?_map] at hτf'
        obtain ⟨f, hf', hfτ⟩ := Option.map_eq_some_iff.mp hτf'
        have hn : n < T_d.constructors.length := by
          by_contra hn
          simp [BC.TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
            BC.Constructor.types] at hf'
        have hctor : T_d.ctor n ∈ T_d.constructors := BC.TypeDecl.ctor_mem hn
        have hfmem : f ∈ (T_d.ctor n).types := List.mem_of_getElem? hf'
        have hfw : f.WellFormed D T_d.tyVarCtx := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfmem
          exact (hD.wellFormedCtors hd).types hctor j hj
        have hdecl : BC.Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcons) ∅ false f :=
          (hD.typeDecl hd).2.2.2.2.2.1.types hn hfmem
        have hFD : FieldDecl D Δ Γ' Ω T₀ T_d n αs' τs₀ :=
          ⟨hd, hn, hex, hw, .adt rfl hd hnp hargs, hnp, hf⟩
        rw [← hfτ, ← substDecl_ctorBinders_fieldL hex hfmem]
        exact .decl hFD (hdecl.forgetHead hD hfw) hfw
          (BC.Ty.noEmptyLifetime_eraseLayout _ (hcons.2.2.1 _ hctor f hfmem))
          (hcons.1 _ hctor f hfmem).1
    | lit h0 | var h0 | tuple h0 _ | mutBorrow h0 _ _ | shrBorrow h0 | mutLoan h0 _
    | shrLoan h0 _ | resBorrow h0 _ _ | resLoan h0 _ _ _ | box h0 _ | bot h0 | fnPtr h0
    | cons h0 _ | symbolic h0 | ifThenElse h0 _ _ =>
        cases h0
  · cases g with
    | adt U L₂ τs₂ =>
        simp only [BC.Ty.substDecl, BC.Ty.adt.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        exact .inr fun U_d n' k τf αs' hαs hd hex hτf =>
          FieldGood.declAdt_field hD hF hfh hgw hne hsub hαs hd hex hτf
    | var a => exact absurd rfl (hv a)
    | _ => simp [BC.Ty.substDecl] at heq

/-- **`FieldGood` is closed under the peel's steps** (`PeelGood`), in the tie context `Γ'^Ω`, with
    no residue (round 30: a declared ADT node is followed into its fields). -/
theorem FieldGood.peelGood (hD : D.WellFormed) :
    PeelGood D Δ.toBC (Env.hctx Γ' Ω) (FieldGood D Δ Γ' Ω) (fun _ => False) where
  box := fun _ h => h.box hD
  tuple := fun _ _ h hm => h.tuple hD hm
  cons := fun _ _ _ _ _ h hm => h.cons hD hm
  mutBorrow := fun _ _ _ h => h.mutBorrow hD
  mutLoan := fun _ _ h => h.mutLoan hD
  shrLoan := fun _ _ h => h.shrLoan hD
  resLoan := fun _ _ _ _ _ h => h.resLoan hD
  resBorrow := fun _ _ _ _ h => h.resBorrow hD
  adt := fun _ _ _ h => (h.adt hD).imp_right .inr

/-- `FieldGood` in any tie context `Γ₁` (round 30, for `node_tie`, whose ties are in the state's
    context): the residue is the ADT types forgettable only in `Γ'^Ω` (pending in `Γ'`). -/
theorem FieldGood.peelGoodIn (hD : D.WellFormed) (Γ₁ : LftCtx) :
    PeelGood D Δ.toBC Γ₁ (FieldGood D Δ Γ' Ω)
      (fun V => BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) ∅ false V) where
  box := fun _ h => h.box hD
  tuple := fun _ _ h hm => h.tuple hD hm
  cons := fun _ _ _ _ _ h hm => h.cons hD hm
  mutBorrow := fun _ _ _ h => h.mutBorrow hD
  mutLoan := fun _ _ h => h.mutLoan hD
  shrLoan := fun _ _ h => h.shrLoan hD
  resLoan := fun _ _ _ _ _ h => h.resLoan hD
  resBorrow := fun _ _ _ _ h => h.resBorrow hD
  adt := fun _ _ _ h => .inr (h.adt hD)

/-- The instantiation of a declared node of a field type that is no type variable (round 33: the
    residue `ChainResidue.foldDecl`, a fold tied to such a node). -/
def DeclNode (V : BC.Ty) : Prop :=
  ∃ (T_d : BC.TypeDecl) (n : Nat) (L : List (Option BC.LftVar)) (τs : List BC.Ty)
    (g : BC.Ty), (∀ a, g ≠ .var a) ∧ V = g.substDecl (T_d.ctorBinders n) L τs

/-- **The residue of a composed mirror** for a subject read along `P` in a content `c` tied to an
    endable, hidden-free BC type `T` (`c.toBC ≤ T`), `Pa` being the structural prefix of `P`
    before its first non-structural step `n --e--> c'`:
    * (no row when `P` is structural: R-IMG-HDR is closed, round 30. `form_chain` runs the generic
      peel `structPath_peelG` with the targets `FieldGood`, which follows a Subtype-Cons-Adt tie
      into the field, through declared ADT nodes too, `FieldGood.declAdt_field`.)
    * `pinHdr` (R-IMG-NEST, header): `n` is a PMB/CMB, but `T` reads no mutable-borrow type at its
      position (it leaves the structural heads above it, or reads a `⊥` or another head there);
    * `nest`: `n` is a PMB/CMB with stored type `τ_c`, `T` reads `&β mut (P' | C)` at its position
      (so the content `c'` of `n` is tied to `C`), and the subject falls into a residue of the
      content `c'` against `C` along the rest `Pb`;
    * otherwise `n` is a path node (`pathNode_cases`: a fake mutable loan, a shared loan, a visible
      reserved loan, a conditional, an activated reserved loan or borrow, or a folded value;
      R-IMG-PATH, round 25), whose BC view is tied to the type `τu` that `T` reads at its position
      (`BC.SubtypeTF.structPath_inv`), or (round 33) that the generic peel reaches, a `FieldGood`
      type, inverted at `n` by `nodeInvG`:
      - `step`: the child `c'` is tied to a `FieldGood` type `U`: the tie of the loan's, the visible reserved loan's or the
        taken branch's content, or the WF tie of an activated reserved loan's or borrow's content
        composed with the future or borrow type it reaches in `τu`. The subject falls into a residue
        of `c'` against `U` along `Pb`;
      - `fold`: `n` is a folded value tied reflexively (its BC view is endable), and the fold mirror
        at the field (`Env.form_fold_core`) leaves `Env.FoldImageResidue`;
      - `pathHdr` (R-IMG-HDR family, only when `ko`): `T` leaves the structural heads strictly
        above `n`, at a non-`⊥` node or at a `⊥` not read down to the subject. With valid
        lifetimes (`ko = false`) nothing is left: the generic peel (`structPath_peelG`,
        `FieldGood.peelGoodIn`, rounds 30, 33) ties `n` to a `FieldGood` type, or finds a node
        above it forgettable in `Γ'^Ω`, whose BC forgettability reaches the subject
        (`bcForgettable_descend_e2`, round 34);
      - `deadRight` (merge with `main`, only when `ko`): a mutable borrow at or above `n` is
        related to `T` only by Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`
        above `n`; at a PMB/CMB `n` itself, the Dead-Right outcome of `subtypeTF_mutBorrow_cur`),
        so `n`'s BC view is forgettable (`BC.SubtypeTF.DeadRightAlong.toF`, descended to `n`),
        in the tie context and hence in `K`. With valid lifetimes that forgettability reaches the
        subject (`Env.form_of_bcForgettable`), as below a `⊥` header;
      - `kill` (only when `ko`): the tie reaches `n`'s BC view through Subtype-Bot or
        Subtype-MutableLoan-RightForget (`τu` is a `⊥` or loan-headed, `n`'s BC view forgettable),
        and `n` is not a fake mutable loan or visible shared loan with `Pb` structural (those read
        the kill-step at the subject, `BC.Forgettable.forgetAt_kill`);
      - `rlLeft` (only when `ko`): `n` is a visible reserved loan whose tie is
        Subtype-ReservedLoan-Left (the content is relaxed to a type forgotten under `&∅ mut`);
      - `foldVia` (round 26): `n` is a folded value tied by Subtype-Adt or -AdtStructAdt to an ADT
        type `T<αs', τs'>`, and the fold mirror through it (`fold_adt_tie`, `Env.form_fold_via`)
        leaves `Env.FoldViaResidue`; a Subtype-AdtStruct tie is composed
        (`fold_adtStruct_tie`);
      - `foldDecl` (rounds 33, 34): `n` is a folded value whose BC view is tied (reflexively, or
        by Subtype-Adt or -AdtStructAdt) to the instantiation of a declared non-variable node of a
        field type (`DeclNode`), and its constructor has existentials. (An existential-free
        constructor ties the field to a `FieldGood` field type, `FieldGood.adt`, from which the
        chain recurses; a fold whose BC view is forgettable in `Γ'^Ω` carries it to the subject,
        `bcForgettable_descend_e2`; a Subtype-AdtStruct tie goes to a `FieldGood` constructor
        field, `FieldGood.cons`.)
    The flag `ko` (round 26) says whether the state's lifetimes may be invalid. With valid
    lifetimes (`ko = false`, `Env.AllValidLifetimes`), a forgettable BC view at a node transports to
    the node's value and descends to the subject (`Env.form_of_bcForgettable`: the anchor premise
    `anchors_dead` follows from `hidden_wf`'s `anchors_hidden`), which closes `kill`, `rlLeft` and
    the `⊥` headers. A `⊥`/VML/`RL(false)`/CRL `n` is no residue: its WF `Forgettable` gives the
    form. -/
inductive ChainResidue (D : BC.DeclCtx) (Δb : BC.TyVarCtx) (K : LftCtx) (ko : Bool) : Value → BC.Ty → PathElems → Prop where
  | pathHdr {c n c' : Value} {T : BC.Ty} {P Pa Pb : PathElems} {e : PathElem} :
      P = Pa ++ e :: Pb → c.StructAlong Pa → Read c Pa n → n.childAt e = some c' →
      ¬ n.StructAlong [e] → (¬ ∃ τ_c, PinnedStored n c' τ_c) → ¬ ForgetShape n →
      (∃ Q₁ e₁ Q₂ τ₁, PathElems.toBCS Pa = Q₁ ++ e₁ :: Q₂ ∧ BC.Ty.StructAt T Q₁ τ₁ ∧
        ¬ τ₁.StructHead ∧
        ((∀ τ_b, τ₁ ≠ .bot τ_b) ∧ ko = true ∨
          ko = true ∧ ¬ (((∃ γ, n = .fakeMutLoan γ c') ∨ ∃ ℓ α, n = .shrLoan true ℓ α c') ∧
            c'.StructAlong Pb))) →
      ChainResidue D Δb K ko c T P
  | kill {c n c' : Value} {T τu : BC.Ty} {P Pa Pb : PathElems} {e : PathElem} :
      P = Pa ++ e :: Pb → c.StructAlong Pa → Read c Pa n → n.childAt e = some c' →
      ¬ n.StructAlong [e] → (¬ ∃ τ_c, PinnedStored n c' τ_c) → ¬ ForgetShape n →
      BC.Ty.StructAt T (PathElems.toBCS Pa) τu →
      (BC.SubtypeInvNodes.BotOrLoan τu ∨ (∃ a p c, τu = BC.Ty.mutBorrow a p c) ∨
        ∃ a t, τu = BC.Ty.shrBorrow a t) →
      ((¬ ∃ γ, n = .fakeMutLoan γ c') ∧ (¬ ∃ ℓ α, n = .shrLoan true ℓ α c') ∨
        ¬ c'.StructAlong Pb) → ko = true →
      ChainResidue D Δb K ko c T P
  | deadRight {c n : Value} {T : BC.Ty} {P Pa Pb : PathElems} {e : PathElem} :
      P = Pa ++ e :: Pb → c.StructAlong Pa → Read c Pa n →
      (∃ (Α₀ : BC.LftSet) (i₀ : Bool), BC.Forgettable D Δb K Α₀ i₀ n.toBC) → ko = true →
      ChainResidue D Δb K ko c T P
  | rlLeft {c c' : Value} {T : BC.Ty} {P Pa Pb : PathElems} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {vis : Bool}
      {τs : List BC.Ty} :
      P = Pa ++ .loan :: Pb → c.StructAlong Pa →
      Read c Pa (.resLoan true ℓ α₀ α τ_p c' vis β₀ β τ_f τs) → ko = true →
      ChainResidue D Δb K ko c T P
  | foldVia {c c' : Value} {T : BC.Ty} {P Pa Pb : PathElems} {k : Nat} {T' : String} {m : Nat}
      {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
      {ζ : Option Lifetime} {φ : Bool} {αs' : List (Option Lifetime)} {τs' : List BC.Ty} :
      P = Pa ++ .field k :: Pb → c.StructAlong Pa →
      Read c Pa (.adt T' m false hdr τs vs ηs ζ φ) → vs[k]? = some c' →
      Env.FoldViaResidue D T' m αs' τs' ηs k c' Pb → ChainResidue D Δb K ko c T P
  | fold {c c' : Value} {T : BC.Ty} {P Pa Pb : PathElems} {k : Nat} {T' : String} {m : Nat}
      {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
      {ζ : Option Lifetime} {φ : Bool} :
      P = Pa ++ .field k :: Pb → c.StructAlong Pa →
      Read c Pa (.adt T' m false hdr τs vs ηs ζ φ) → vs[k]? = some c' →
      Env.FoldImageResidue D T' m hdr τs ηs k c' Pb → ChainResidue D Δb K ko c T P
  | foldDecl {c c' : Value} {T V : BC.Ty} {P Pa Pb : PathElems} {k : Nat} {T' : String}
      {m : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
      P = Pa ++ .field k :: Pb → c.StructAlong Pa →
      Read c Pa (.adt T' m false hdr τs vs ηs ζ φ) → vs[k]? = some c' →
      (∃ Α', BC.Subtype D Δb K Α' (Value.adt T' m false hdr τs vs ηs ζ φ).toBC V) →
      DeclNode V → (∀ T_d, D.HasTypeDecl T' T_d → T_d.ctorExists m ≠ []) →
      ChainResidue D Δb K ko c T P
  | step {c n c' : Value} {T U : BC.Ty} {P Pa Pb : PathElems} {e : PathElem} :
      P = Pa ++ e :: Pb → c.StructAlong Pa → Read c Pa n → n.childAt e = some c' →
      ¬ n.StructAlong [e] → ChainResidue D Δb K ko c' U Pb → ChainResidue D Δb K ko c T P
  | pinHdr {c n c' : Value} {T τ_c : BC.Ty} {P Pa Pb : PathElems} {e : PathElem} :
      P = Pa ++ e :: Pb → c.StructAlong Pa → Read c Pa n → n.childAt e = some c' →
      PinnedStored n c' τ_c →
      (∀ β P' C, ¬ BC.Ty.StructAt T (PathElems.toBCS Pa) (.mutBorrow β P' C)) →
      ChainResidue D Δb K ko c T P
  | nest {c n c' : Value} {T τ_c P' C : BC.Ty} {β : Option BC.LftVar} {P Pa Pb : PathElems}
      {e : PathElem} :
      P = Pa ++ e :: Pb → c.StructAlong Pa → Read c Pa n → n.childAt e = some c' →
      PinnedStored n c' τ_c → BC.Ty.StructAt T (PathElems.toBCS Pa) (.mutBorrow β P' C) →
      ChainResidue D Δb K ko c' C Pb → ChainResidue D Δb K ko c T P

/-- `x` is tied (trans-free, at some index) to a type of `G` (round 33). -/
def TiedG (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₁ : LftCtx) (G : BC.Ty → Prop)
    (x : BC.Ty) : Prop :=
  ∃ Α' V, BC.SubtypeTF D Δ Γ₁ Α' x V ∧ G V

/-- **`BC.SubtypeInvNodes.NodeInv` for a target predicate `G`** (round 33): what `σ ≤ U` ties the
    children of `σ`'s head to, with `G` in place of "well formed, endable, naming only lifetimes of
    `U`". -/
def NodeInvG (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₁ : LftCtx) (G : BC.Ty → Prop)
    (σ U : BC.Ty) : Prop :=
  (∀ γ σc, σ = .mutLoan γ σc → TiedG D Δ Γ₁ G σc ∨ BC.SubtypeInvNodes.Killed D Δ Γ₁ U σ) ∧
  (∀ γ σc, σ = .shrLoan γ σc → TiedG D Δ Γ₁ G σc ∨ BC.SubtypeInvNodes.Killed D Δ Γ₁ U σ) ∧
  (∀ s σ₀ σ₁, σ = .ifThenElse s σ₀ σ₁ →
    (TiedG D Δ Γ₁ G σ₀ ∧ TiedG D Δ Γ₁ G σ₁) ∨ BC.SubtypeInvNodes.Killed D Δ Γ₁ U σ) ∧
  (∀ a p σc b f, σ = .resLoan a p σc b f →
    ((TiedG D Δ Γ₁ G σc ∨
        ∃ Α' e, BC.Subtype D Δ Γ₁ Α' σc e ∧ BC.Forgettable D Δ Γ₁ ∅ false (.mutBorrow none p e)) ∧
      TiedG D Δ Γ₁ G (.mutLoan b f)) ∨ BC.SubtypeInvNodes.Killed D Δ Γ₁ U σ) ∧
  (∀ a p b f, σ = .resBorrow a p b f →
    TiedG D Δ Γ₁ G (.mutBorrow b f p) ∨ BC.SubtypeInvNodes.Killed D Δ Γ₁ U σ) ∧
  (∀ T αs τs, σ = .adt T αs τs →
    G σ ∨ BC.SubtypeInvNodes.Killed D Δ Γ₁ U σ ∨
      ∃ V Α', BC.SubtypeTF D Δ Γ₁ Α' σ V ∧ G V ∧
        ((∃ αs' τs', V = .adt T αs' τs') ∨ ∃ n τs' υs, V = .cons T n τs' υs))

/-- A `NodeInvG` keeps its ties under a change of target, the kills being re-read at the new
    target. -/
theorem NodeInvG.lift {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ : LftCtx} {G : BC.Ty → Prop}
    {σ U U' : BC.Ty} (h : NodeInvG D Δ Γ₁ G σ U) (hU : BC.SubtypeInvNodes.BotOrLoan U') :
    NodeInvG D Δ Γ₁ G σ U' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun γ σc hσ => ?_, fun γ σc hσ => ?_, fun s σ₀ σ₁ hσ => ?_, fun a p σc b f hσ => ?_,
    fun a p b f hσ => ?_, fun T αs τs hσ => ?_⟩
  · rcases h1 γ σc hσ with h | ⟨hk, -⟩
    · exact .inl h
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h2 γ σc hσ with h | ⟨hk, -⟩
    · exact .inl h
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h3 s σ₀ σ₁ hσ with h | ⟨hk, -⟩
    · exact .inl h
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h4 a p σc b f hσ with h | ⟨hk, -⟩
    · exact .inl h
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h5 a p b f hσ with h | ⟨hk, -⟩
    · exact .inl h
    · exact .inr ⟨hk, .inl hU⟩
  · rcases h6 T αs τs hσ with h | ⟨hk, -⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨hk, .inl hU⟩)
    · exact .inr (.inr h)

/-- A killed `σ` inverts as `NodeInvG` at every head. -/
theorem NodeInvG.killed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ : LftCtx} {G : BC.Ty → Prop}
    {σ U : BC.Ty} (hk : BC.SubtypeInvNodes.Killed D Δ Γ₁ U σ) : NodeInvG D Δ Γ₁ G σ U :=
  ⟨fun _ _ _ => .inr hk, fun _ _ _ => .inr hk, fun _ _ _ _ => .inr hk,
    fun _ _ _ _ _ _ => .inr hk, fun _ _ _ _ _ => .inr hk, fun _ _ _ _ => .inr (.inl hk)⟩

/-- **The node inversion, generic** (`BC.SubtypeInvNodes.nodeInv` for a `PeelGood` target closed
    also under the branches of a conditional and the content of a reserved loan; round 33, for
    `node_tie` over `FieldGood` targets). The `…-Right` rules are peeled by recursion on the loan
    nesting of `U`. -/
theorem nodeInvG {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ : LftCtx} {G R : BC.Ty → Prop}
    (hG : PeelGood D Δ Γ₁ G R)
    (hite : ∀ s t₀ t₁, G (.ifThenElse s t₀ t₁) → G t₀ ∧ G t₁)
    (hrlc : ∀ a p c b f, G (.resLoan a p c b f) → G c) {σ : BC.Ty} :
    ∀ (U : BC.Ty) {Α : BC.LftSet}, BC.SubtypeTF D Δ Γ₁ Α σ U → G U → NodeInvG D Δ Γ₁ G σ U
  | U, Α, h, hg => by
    have hh := h
    cases h with
    | refl h0 =>
        subst h0
        refine ⟨fun γ σc hσ => ?_, fun γ σc hσ => ?_, fun s σ₀ σ₁ hσ => ?_,
          fun a p σc b f hσ => ?_, fun a p b f hσ => ?_, fun T αs τs hσ => ?_⟩
        · subst hσ
          exact .inl ⟨∅, σc, .refl rfl, hG.mutLoan _ _ hg⟩
        · subst hσ
          exact .inl ⟨∅, σc, .refl rfl, hG.shrLoan _ _ hg⟩
        · subst hσ
          obtain ⟨hg₀, hg₁⟩ := hite _ _ _ hg
          exact .inl ⟨⟨∅, σ₀, .refl rfl, hg₀⟩, ⟨∅, σ₁, .refl rfl, hg₁⟩⟩
        · subst hσ
          exact .inl ⟨.inl ⟨∅, σc, .refl rfl, hrlc _ _ _ _ _ hg⟩,
            ⟨∅, _, .refl rfl, hG.resLoan _ _ _ _ _ hg⟩⟩
        · subst hσ
          exact .inl ⟨∅, _, .refl rfl, hG.resBorrow _ _ _ _ hg⟩
        · subst hσ
          exact .inl hg
    | mutLoan h0 h1 _ hsub =>
        subst h0 h1
        refine ⟨fun γ' σc' hσ => ?_, nofun, nofun, nofun, nofun, nofun⟩
        obtain ⟨rfl, rfl⟩ := BC.Ty.mutLoan.inj hσ
        exact .inl ⟨_, _, hsub, hG.mutLoan _ _ hg⟩
    | mutLoanDeadLeft h0 h1 _ hsub =>
        subst h0 h1
        refine ⟨fun γ' σc' hσ => ?_, nofun, nofun, nofun, nofun, nofun⟩
        obtain ⟨rfl, rfl⟩ := BC.Ty.mutLoan.inj hσ
        exact .inl ⟨_, _, hsub, hg⟩
    | shrLoan h0 h1 _ hsub =>
        subst h0 h1
        refine ⟨nofun, fun γ' σc' hσ => ?_, nofun, nofun, nofun, nofun⟩
        obtain ⟨rfl, rfl⟩ := BC.Ty.shrLoan.inj hσ
        exact .inl ⟨_, _, hsub, hG.shrLoan _ _ hg⟩
    | shrLoanSubsumed h0 h1 _ _ hsub =>
        subst h0 h1
        refine ⟨nofun, fun γ' σc' hσ => ?_, nofun, nofun, nofun, nofun⟩
        obtain ⟨rfl, rfl⟩ := BC.Ty.shrLoan.inj hσ
        exact .inl ⟨_, _, hsub, hg⟩
    | shrLoanDeadLeft h0 h1 _ hsub =>
        subst h0 h1
        refine ⟨nofun, fun γ' σc' hσ => ?_, nofun, nofun, nofun, nofun⟩
        obtain ⟨rfl, rfl⟩ := BC.Ty.shrLoan.inj hσ
        exact .inl ⟨_, _, hsub, hg⟩
    | ifThenElse h0 h1 hsub₀ hsub₁ =>
        subst h0 h1
        refine ⟨nofun, nofun, fun s' σ₀' σ₁' hσ => ?_, nofun, nofun, nofun⟩
        obtain ⟨rfl, rfl, rfl⟩ := BC.Ty.ifThenElse.inj hσ
        obtain ⟨hg₀, hg₁⟩ := hite _ _ _ hg
        exact .inl ⟨⟨_, _, hsub₀, hg₀⟩, ⟨_, _, hsub₁, hg₁⟩⟩
    | resLoan h0 h1 _ hββ _ hsubc hsubf _ =>
        subst h0 h1
        refine ⟨nofun, nofun, nofun, fun a' p' σc' b' f' hσ => ?_, nofun, nofun⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := BC.Ty.resLoan.inj hσ
        exact .inl ⟨.inl ⟨_, _, hsubc, hrlc _ _ _ _ _ hg⟩,
          ⟨_, _, .mutLoan rfl rfl hββ hsubf, hG.resLoan _ _ _ _ _ hg⟩⟩
    | resLoanLeft h0 _ _ hsubc _ hfg hsubf _ =>
        subst h0
        refine ⟨nofun, nofun, nofun, fun a' p' σc' b' f' hσ => ?_, nofun, nofun⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := BC.Ty.resLoan.inj hσ
        exact .inl ⟨.inr ⟨_, _, hsubc, hfg⟩, ⟨_, _, hsubf, hg⟩⟩
    | resBorrow h0 h1 _ hββ hsubp hsubf hwf =>
        subst h0 h1
        refine ⟨nofun, nofun, nofun, nofun, fun a' p' b' f' hσ => ?_, nofun⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Ty.resBorrow.inj hσ
        exact .inl ⟨_, _, .mutBorrow rfl rfl hββ hsubf hsubp hwf, hG.resBorrow _ _ _ _ hg⟩
    | resBorrowLeft h0 _ hsub =>
        subst h0
        refine ⟨nofun, nofun, nofun, nofun, fun a' p' b' f' hσ => ?_, nofun⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Ty.resBorrow.inj hσ
        exact .inl ⟨_, _, hsub, hg⟩
    | adt h0 h1 =>
        subst h0 h1
        refine ⟨nofun, nofun, nofun, nofun, nofun, fun T' αs' τs' hσ => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := BC.Ty.adt.inj hσ
        exact .inr (.inr ⟨_, _, hh, hg, .inl ⟨_, _, rfl⟩⟩)
    | adtStructAdt _ h0 h1 =>
        subst h0 h1
        refine ⟨nofun, nofun, nofun, nofun, nofun, fun T' αs' τs' hσ => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := BC.Ty.adt.inj hσ
        exact .inr (.inr ⟨_, _, hh, hg, .inl ⟨_, _, rfl⟩⟩)
    | adtStruct _ h0 h1 =>
        subst h0 h1
        refine ⟨nofun, nofun, nofun, nofun, nofun, fun T' αs' τs' hσ => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := BC.Ty.adt.inj hσ
        exact .inr (.inr ⟨_, _, hh, hg, .inr ⟨_, _, _, rfl⟩⟩)
    | bot h0 h1 hf _ _ =>
        subst h0 h1
        exact NodeInvG.killed ⟨⟨_, _, hf⟩, .inl (.inl ⟨_, rfl⟩)⟩
    | mutLoanRightForget h0 h1 _ hf =>
        subst h0 h1
        exact NodeInvG.killed ⟨⟨_, _, hf⟩, .inl (.inr (.inl ⟨_, _, rfl⟩))⟩
    | mutBorrowDeadRight h1 _ hf _ _ =>
        subst h1
        exact NodeInvG.killed ⟨⟨_, _, hf⟩, .inr (.inl ⟨_, _, _, rfl⟩)⟩
    | shrBorrowDeadRight h1 _ hf _ =>
        subst h1
        exact NodeInvG.killed ⟨⟨_, _, hf⟩, .inr (.inr ⟨_, _, rfl⟩)⟩
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact (nodeInvG hG hite hrlc _ hsub (hG.mutLoan _ _ hg)).lift (.inr (.inl ⟨_, _, rfl⟩))
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact (nodeInvG hG hite hrlc _ hsub (hG.shrLoan _ _ hg)).lift
          (.inr (.inr (.inl ⟨_, _, rfl⟩)))
    | resLoanRight h1 _ _ _ hsub _ _ =>
        subst h1
        exact (nodeInvG hG hite hrlc _ hsub (hG.resLoan _ _ _ _ _ hg)).lift
          (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
    | resBorrowRight h1 hsub _ =>
        subst h1
        exact (nodeInvG hG hite hrlc _ hsub (hG.resBorrow _ _ _ _ hg)).lift
          (.inr (.inr (.inr (.inr ⟨_, _, _, _, rfl⟩))))
    | literalValue h0 _ | symbolicElim h0 _ | symbolicSubtype h0 _ _ | symbolicLeft h0 _
    | mutBorrow h0 _ _ _ _ _ | shrBorrow h0 _ _ _ | box h0 _ _ | tuple h0 _ _ _
    | cons h0 _ _ _ _ _ _ | consAdt _ h0 _ _ _ _ _ _ _ _ _ _ _ | fnPtr h0 _ _ =>
        subst h0
        exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
termination_by U => BC.SubtypeInvNodes.loanDepth U
decreasing_by
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega
  · subst_vars
    simp only [BC.SubtypeInvNodes.loanDepth]
    omega

/-- A child `c'` tied to `x`, with `x` tied to a type of `G`, is tied to a type of `G` (round 33,
    replacing `tie_step` over endable targets). -/
theorem tie_stepG {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx} {G : BC.Ty → Prop}
    {c' : Value} {x : BC.Ty} {Α₁ : BC.LftSet} (hx : HasType D Δ K Α₁ c' x)
    (hT : TiedG D Δ.toBC K G x) : ∃ Α' U, HasType D Δ K Α' c' U ∧ G U := by
  obtain ⟨Α', V, hsub, hV⟩ := hT
  exact ⟨Α₁ ∪ Α', V,
    BC.Subtype.trans (BC.Subtype.mono_alpha hx Finset.subset_union_left)
      (BC.Subtype.mono_alpha hsub.toSubtype Finset.subset_union_right), hV⟩

/-- `ForgetAt` composes after a structural path. -/
theorem forgetAt_of_structAt {u m x : BC.Ty} {R : BC.PathElems} (h : BC.Ty.StructAt u R m)
    (hx : BC.Ty.ForgetAt m x) : BC.Ty.ForgetAt u x := by
  induction h with
  | nil => exact hx
  | box _ ih => exact .box (ih hx)
  | tuple hget _ ih => exact .tuple (List.mem_of_getElem? hget) (ih hx)
  | cons hget _ ih => exact .cons (List.mem_of_getElem? hget) (ih hx)
  | mutBorrow _ ih => exact .mutBorrow (ih hx)

/-- The kill-step of a forgettable type read at a dead plain mutable borrow (`ForgetAt`): its form,
    in the forgettability context. -/
theorem kill_form {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx} (hD : D.WellFormed)
    {σ τ_p : BC.Ty} {w : Value}
    (hfa : BC.Ty.ForgetAt σ (.mutBorrow none τ_p w.toBC))
    (hw : BC.Ty.WellFormed D Δ.toBC σ)
    (hk : ∃ Α inside, BC.Forgettable D Δ.toBC K Α inside σ) :
    HasType D Δ K ∅ w τ_p := by
  obtain ⟨Α, inside, hf⟩ := hk
  have h := BC.Forgettable.forgetAt_kill hD hfa rfl hw hf
  simp only [BC.LftVar.toFree?, BC.LftCtx.killOpt] at h
  exact h

/-- **A fold tied by Subtype-AdtStruct** (R-IMG-PATH, former row `foldTie`, round 26). Let a
    folded value, read at `Pn` in a binding of a state `Ω` well formed in `Γ` with `hidden_wf`,
    have its BC view tied (in `Γ^Ω`) to a constructor type `cons T' n' τs' υs`. Subtype-AdtStruct
    is the only such tie: the
    declaration has one constructor without existentials, so the fold's field `k` is tied (the WF
    clause) to its own instantiated field type, which the tie relates to `υs[k]` (round 34: for
    any constructor type, the target predicate being the caller's). -/
theorem fold_adtStruct_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings)
    {Pn : PathElems} {T' : String} {m : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrn : Read root Pn (.adt T' m false hdr τs vs ηs ζ φ)) (hζ : ζ = none) {k : Nat}
    {c' : Value} (hk : vs[k]? = some c') {αs' : List (Option BC.LftVar)}
    (hσ : (Value.adt T' m false hdr τs vs ηs ζ φ).toBC = .adt T' αs' τs) {Α₃ : BC.LftSet}
    {n' : Nat} {τs' υs : List BC.Ty}
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₃ (.adt T' αs' τs) (.cons T' n' τs' υs)) :
    ∃ Α' U, HasType D Δ (Env.hctx Γ Ω) Α' c' U ∧ U ∈ υs := by
  have hD := hwf.declsWf
  subst hζ
  have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
  obtain ⟨T_d, hd, hcons, -, -, -, -, hηs, hlenf, -, hhas, -, -⟩ := hwn
  obtain ⟨⟨αs, θ₀⟩, rfl⟩ : ∃ h, hdr = some h := by
    cases hdr with
    | none => exact absurd (hcons.mpr rfl) (by simp)
    | some h => exact ⟨h, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenf hhas
  simp only [Value.toBC, adt_args_coe, BC.Ty.adt.injEq, true_and, and_true] at hσ
  obtain ⟨hkv, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  have hkτ : k < (T_d.fieldTypesExists m αs τs (ηs.map some)).length := hlenf ▸ hkv
  have htie := hhas trivial k hkv hkτ
  simp only [BC.LftCtx.killOpt, hvk] at htie
  cases hsub with
  | adtStruct _ h0 h1 hd₀ _ hc1 hc0 _ _ hτf hlenυ hfields _ _ =>
      simp only [BC.Ty.adt.injEq] at h0
      simp only [BC.Ty.cons.injEq] at h1
      obtain ⟨rfl, hα₀, rfl⟩ := h0
      obtain ⟨-, rfl, rfl, rfl⟩ := h1
      obtain rfl := hd.unique hd₀
      rw [← hσ] at hα₀
      have hα : αs = _ := List.map_injective_iff.mpr
        (fun a b h => BC.LftVar.ofOpt_inj.mp h) hα₀
      subst hα
      have hm0 : m = 0 := by
        by_contra hm0
        have hkτ' := hkτ
        simp [BC.TypeDecl.fieldTypesExists_eq_substDecl, BC.TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ m by omega)] at hkτ'
      subst hm0
      have hη : ηs = [] := by
        have h := (hηs rfl).1
        rw [hc0] at h
        exact List.eq_nil_of_length_eq_zero h
      subst hη
      subst hτf
      simp only [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hc0] at hkτ htie
      have hkυ : k < υs.length := hlenυ ▸ hkτ
      have hυ : υs[k] ∈ υs := List.getElem_mem hkυ
      exact ⟨_ ∪ Α₃, υs[k],
        BC.Subtype.trans (BC.Subtype.mono_alpha htie Finset.subset_union_left)
          (BC.Subtype.mono_alpha (hfields k hkτ).toSubtype Finset.subset_union_right), hυ⟩
  | _ => exfalso; simp_all

/-- **The field relation of a fold tied by Subtype-Adt or -AdtStructAdt** (round 34, split from
    `fold_adt_tie`). Let a folded value have its BC view tied (in `Γ^Ω`) to an ADT type
    `T<αsV, τs'>`. Its own instantiated field types are related to those of `T<αs', τs'>`
    (`αsV = αs'`): Subtype-Refl, Subtype-Adt (the declaration's variance,
    `BC.TypeDecl.fieldTypes_subtype`) or Subtype-AdtStructAdt (its field premises, the single
    constructor having no existentials). -/
theorem fold_adt_fields {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings)
    {Pn : PathElems} {T' : String} {m : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrn : Read root Pn (.adt T' m false hdr τs vs ηs ζ φ)) (hζ : ζ = none)
    {αs₀ : List (Option BC.LftVar)}
    (hσ : (Value.adt T' m false hdr τs vs ηs ζ φ).toBC = .adt T' αs₀ τs) {Α₃ : BC.LftSet}
    {αsV : List (Option BC.LftVar)} {τs' : List BC.Ty}
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₃ (.adt T' αs₀ τs) (.adt T' αsV τs')) :
    ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (αs' : List (Option Lifetime)),
      hdr = some (αs, θ₀) ∧ αsV = αs'.map BC.LftVar.ofOpt ∧
      ∀ (T_d : BC.TypeDecl), D.HasTypeDecl T' T_d → ∀ k'
        (_ : k' < (T_d.fieldTypesExists m αs τs (ηs.map some)).length)
        (_ : k' < (T_d.fieldTypesExists m αs' τs' (ηs.map some)).length),
        ∃ Α', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' (T_d.fieldTypesExists m αs τs (ηs.map some))[k']
          (T_d.fieldTypesExists m αs' τs' (ηs.map some))[k'] := by
  have hD := hwf.declsWf
  subst hζ
  have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
  have hwnBC := hwn.toBC.toWF hwn.toBC_closed
  obtain ⟨T_d, hd, hcons, -, -, -, -, hηs, -, -, -, -, -⟩ := hwn
  obtain ⟨⟨αs, θ₀⟩, rfl⟩ : ∃ h, hdr = some h := by
    cases hdr with
    | none => exact absurd (hcons.mpr rfl) (by simp)
    | some h => exact ⟨h, rfl⟩
  simp only [Value.toBC, adt_args_coe, BC.Ty.adt.injEq, true_and, and_true] at hσ hwnBC
  subst hσ
  obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwnBC
  obtain rfl := hd.unique hdw
  have hinj : ∀ {xs ys : List (Option Lifetime)},
      xs.map BC.LftVar.ofOpt = ys.map BC.LftVar.ofOpt → xs = ys := fun h =>
    List.map_injective_iff.mpr (fun a b h => BC.LftVar.ofOpt_inj.mp h) h
  cases hsub with
  | refl he =>
      simp only [BC.Ty.adt.injEq, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨αs, θ₀, αs, rfl, rfl, fun _ _ _ _ _ => ⟨∅, .reflOld rfl⟩⟩
  | adt h0 h1 hd₀ hlenα hα hlenτ hτ hfn hw' _ =>
      simp only [BC.Ty.adt.injEq] at h0 h1
      obtain ⟨rfl, hα₀, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      obtain rfl := hinj hα₀
      obtain rfl := hd.unique hd₀
      have hτ' : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC (Env.hctx Γ Ω)
          (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j] := by
        intro j hj
        unfold BC.TypeDecl.adtMode
        split
        · exact hfn j hj ‹_›
        · exact (hτ j hj).toSubtypeV
      have hargs' : ∀ v ∈ τs', v.WellFormed D Δ.toBC := fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact hw' j hj
      have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
        ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
          fun v hv => (hargs' v hv).toL,
          List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
            simp only [List.getElem_map]
            exact (hτ' j (by simpa using hj)).toShape,
          fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
      refine ⟨αs, θ₀, _, rfl, rfl, fun T_d' hd' k' hk₁ _ => ?_⟩
      obtain rfl := hd.unique hd'
      exact ⟨∅, BC.TypeDecl.fieldTypesExists_subtype (γs := ηs.map some) (hD.consistent hd)
        (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hok hlenα hα hlenτ hτ'
        hargs hargs' k' hk₁⟩
  | adtStructAdt _ h0 h1 hd₀ hone hex _ _ _ _ _ hfields _ =>
      simp only [BC.Ty.adt.injEq] at h0 h1
      obtain ⟨rfl, hα₀, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      obtain rfl := hinj hα₀
      obtain rfl := hd.unique hd₀
      refine ⟨αs, θ₀, _, rfl, rfl, fun T_d' hd' k' hk₁ hk₂ => ?_⟩
      obtain rfl := hd.unique hd'
      have hm0 : m = 0 := by
        by_contra hm0
        have hk₁' := hk₁
        simp [BC.TypeDecl.fieldTypesExists_eq_substDecl, BC.TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ m by omega)] at hk₁'
      subst hm0
      have hη : ηs = [] := by
        have h := (hηs rfl).1
        rw [hex] at h
        exact List.eq_nil_of_length_eq_zero h
      subst hη
      simp only [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hk₁ hk₂ ⊢
      exact ⟨_, (hfields k' hk₁).toSubtype⟩
  | _ => exfalso; simp_all

/-- **A fold tied by Subtype-Adt or -AdtStructAdt** (R-IMG-PATH, former row `foldTie`, round 26).
    Let a folded value, read at `Pn` in a binding of a state `Ω` well formed in `Γ` with
    `hidden_wf`, have its BC view tied (in `Γ^Ω`) to an ADT type `T<αs', τs'>` that is well
    formed, endable in `Γ'` and hidden-free. The fold's own instantiated field types are related to those of `T<αs', τs'>`
    (Subtype-Adt: the declaration's variance, `BC.TypeDecl.fieldTypes_subtype`;
    Subtype-AdtStructAdt: its field premises, the single constructor having no existentials), so
    the fold mirror goes through `T<αs', τs'>` (`Env.form_fold_via`). -/
theorem fold_adt_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hle : BC.Ctx.Le Γ Γ')
    {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings)
    {Pn : PathElems} {T' : String} {m : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrn : Read root Pn (.adt T' m false hdr τs vs ηs ζ φ)) (hζ : ζ = none) {k : Nat}
    {c' : Value} (hk : vs[k]? = some c') {Pb : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : Read c' Pb (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    {αs₀ : List (Option BC.LftVar)}
    (hσ : (Value.adt T' m false hdr τs vs ηs ζ φ).toBC = .adt T' αs₀ τs) {Α₃ : BC.LftSet}
    {αsV : List (Option BC.LftVar)} {τs' : List BC.Ty}
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₃ (.adt T' αs₀ τs) (.adt T' αsV τs'))
    (hVe : (BC.Ty.adt T' αsV τs').Endable D Δ.toBC Γ')
    (hVw : (BC.Ty.adt T' αsV τs').WellFormed D Δ.toBC)
    (hVH : ∀ z ∈ Ω.hidden, z ∉ (BC.Ty.adt T' αsV τs').lifetimes) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨
      ∃ αs' : List (Option Lifetime), αsV = αs'.map BC.LftVar.ofOpt ∧
        Env.FoldViaResidue D T' m αs' τs' ηs k c' Pb := by
  obtain ⟨αs, θ₀, αs', rfl, rfl, hfs⟩ := fold_adt_fields hwf hm hrn hζ hσ hsub
  subst hζ
  exact (Env.form_fold_via hwf hhw hle hm hrn hVe hVw hVH hfs hk hr).imp_right
    fun h => ⟨αs', rfl, h⟩

/-- **The WF tie of a field of an unanchored fold** (round 34): the field `k` is tied in `Γ^Ω` to
    the fold's own instantiated field type, at its hidden existentials; an existential-free
    constructor has no hidden list. -/
theorem fold_ownField_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings)
    {Pn : PathElems} {T' : String} {m : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrn : Read root Pn (.adt T' m false hdr τs vs ηs ζ φ)) (hζ : ζ = none) {k : Nat}
    {c' : Value} (hk : vs[k]? = some c') :
    ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (τf : BC.Ty)
      (Α : BC.LftSet), hdr = some (αs, θ₀) ∧ D.HasTypeDecl T' T_d ∧
      (T_d.fieldTypesExists m αs τs (ηs.map some))[k]? = some τf ∧
      HasType D Δ (Env.hctx Γ Ω) Α c' τf ∧ (T_d.ctorExists m = [] → ηs = []) := by
  have hD := hwf.declsWf
  subst hζ
  have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
  obtain ⟨T_d, hd, hcons, -, -, -, -, hηs, hlenf, -, hhas, -, -⟩ := hwn
  obtain ⟨⟨αs, θ₀⟩, rfl⟩ : ∃ h, hdr = some h := by
    cases hdr with
    | none => exact absurd (hcons.mpr rfl) (by simp)
    | some h => exact ⟨h, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenf hhas
  obtain ⟨hkv, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  have hkτ : k < (T_d.fieldTypesExists m αs τs (ηs.map some)).length := hlenf ▸ hkv
  have htie := hhas trivial k hkv hkτ
  simp only [BC.LftCtx.killOpt, hvk] at htie
  refine ⟨αs, θ₀, T_d, _, _, rfl, hd, List.getElem?_eq_getElem hkτ, htie, fun hex => ?_⟩
  have h := (hηs rfl).1
  rw [hex] at h
  exact List.eq_nil_of_length_eq_zero h

/-- **The invisible children** (round 34): a step into a child BC does not see, at no
    forgettability source and no type-variable payload, enters a PMB/CMB content, an activated
    reserved loan's or borrow's content, or a folded value's field. -/
theorem invisibleChild_cases_e2 {y c : Value} {e : PathElem} (hc : y.childAt e = some c)
    (hv : y.visibleChildAt e = none) (hfs : ¬ ForgetShape y) (hev : e ≠ .var) :
    (∃ τ_c, PinnedStored y c τ_c) ∨
      (∃ a τ_p τ_c β τ_f, y = .activatedResLoan a τ_p τ_c β τ_f c) ∨
      (∃ α τ_p β τ_f, y = .activatedResBorrow α τ_p β τ_f c) ∨
      ∃ (T : String) (m : Nat) (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat),
        y = .adt T m false hdr τs vs ηs ζ φ ∧ e = .field k := by
  cases y with
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl ⟨τ_c, .inl ⟨ℓ, α₀, β, τ_p_0, τ_p, rfl⟩⟩
      | _ => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_c_0 τ_p τ_c v =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl ⟨τ_c, .inr ⟨ℓ, Α_c, α, τ_p_0, τ_c_0, τ_p, rfl⟩⟩
      | _ => simp [Value.childAt] at hc
  | activatedResLoan a τ_p τ_c β τ_f v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inl ⟨a, τ_p, τ_c, β, τ_f, rfl⟩)
      | _ => simp [Value.childAt] at hc
  | activatedResBorrow α τ_p β τ_f v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inl ⟨α, τ_p, β, τ_f, rfl⟩))
      | _ => simp [Value.childAt] at hc
  | adt T m cons hdr τs vs ηs ζ φ =>
      cases cons with
      | false =>
          cases e with
          | field k => exact .inr (.inr (.inr ⟨T, m, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl⟩))
          | _ => simp [Value.childAt] at hc
      | true =>
          cases e with
          | field k => simp [Value.childAt, Value.visibleChildAt] at hc hv; simp_all
          | _ => simp [Value.childAt] at hc
  | var x v =>
      cases e with
      | var => exact absurd rfl hev
      | _ => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none => cases e with | _ => simp [Value.childAt] at hc
      | some v => exact absurd (.inl ⟨v, τ, rfl⟩) hfs
  | virtualMutLoan α₀ α v τ_f τs => exact absurd (.inr (.inl ⟨α₀, α, v, τ_f, τs, rfl⟩)) hfs
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      exact absurd (.inr (.inr (.inr (.inl ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, v, rfl⟩)))) hfs
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | false => exact absurd (.inr (.inr (.inl ⟨ℓ, α₀, α, τ_p, v, vis, β₀, β, τ_f, τs, rfl⟩))) hfs
      | true =>
          cases e with
          | loan => simp [Value.visibleChildAt] at hv
          | _ => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i => simp [Value.childAt, Value.visibleChildAt] at hc hv; simp_all
      | _ => simp [Value.childAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | fakeMutLoan γ v =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | shrLoan vis ℓ α v =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | box v =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | ifThenElse s b v τ_i_0 τ =>
      cases e with
      | ifThenElse => simp [Value.visibleChildAt] at hv
      | _ => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr => cases e with | _ => simp [Value.childAt] at hc
  | deadMutBorrow α a b c' d o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v => exact absurd (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, v, rfl⟩))))) hfs
  | deadShrBorrow α a b o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v => exact absurd (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, v, rfl⟩))))) hfs

/-- **BC forgettability descends to the subject through invisible containers** (round 34,
    `reports/bc3-inv-nest.md` §3; `pathHdr` (a)). In a state well formed in `Γ` with `hidden_wf`
    and a weakening `Γ'`, let a value `y` read in a binding have its BC view forgettable in
    `Γ'^Ω`, and read a dead plain mutable borrow along `Q` (no type-variable payload). Then the
    borrow has its form in `Γ'^Ω`, or `Q` enters a field of a folded value. At a BC-visible child
    the BC forgettability descends (`Value.toBC_forgettable_visibleChild_e2`); at a PMB/CMB,
    activated reserved loan or borrow, the content's WF tie (lifted to `Γ'^Ω`) reaches a component
    of the forgettable BC view, which Forgettable-Subtype carries to the content; below a
    forgettability source, its WF `Forgettable` gives the form (`Env.wfForgettableDeadForm`). -/
theorem bcForgettable_descend_e2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hle : BC.Ctx.Le Γ Γ')
    {i : Nat} {b : Binder} {root : Value} (hb : Ω.bindings[i]? = some (b, root))
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ (Q : PathElems) {Py : PathElems} {y : Value} {Α : BC.LftSet} {inside : Bool},
      Read root Py y → BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α inside y.toBC →
      y.AnchorsHidden → (∀ e ∈ Q, e ≠ .var) → Read y Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p
  | [], Py, y, Α, inside, hy, hf, _, _, hr => by
      have hD := hwf.declsWf
      obtain rfl := Read.det hr (.base rfl rfl)
      have hwm := (hwf.bindingsWf _ (List.mem_of_getElem? hb)).read_at hy hD
      have hwmBC := hwm.toBC.toWF hwm.toBC_closed
      simp only [Value.toBC] at hf hwmBC
      exact kill_form hD .nil hwmBC ⟨_, _, hf⟩
  | e :: Q, Py, y, Α, inside, hy, hf, hanc, hnv, hr => by
      have hD := hwf.declsWf
      have hm := List.mem_of_getElem? hb
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hyc : Read root (Py ++ [e]) c :=
        Read.append hy (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      have hnvQ : ∀ e' ∈ Q, e' ≠ .var := fun e' he' => hnv e' (List.mem_cons_of_mem _ he')
      have hwy := (hwf.bindingsWf _ hm).read_at hy hD
      have hwyBC := hwy.toBC.toWF hwy.toBC_closed
      have hrec : e ≠ .bot → (∃ Α' i', BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α' i' c.toBC) →
          HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p := fun hnb ⟨Α', i', hf'⟩ =>
        bcForgettable_descend_e2 hwf hhw hle hb Q hyc hf' (hanc.childAt_e2 hc hnb) hnvQ hrc
      /- a content tied (WF, in `Γ^Ω`) to a forgettable type of `Γ'^Ω` is forgettable -/
      have hsub : ∀ {Α₁ Α₂ : BC.LftSet} {i₂ : Bool} {τ : BC.Ty},
          HasType D Δ (Env.hctx Γ Ω) Α₁ c τ → BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α₂ i₂ τ →
          ∃ Α' i', BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α' i' c.toBC := fun ht hτ =>
        ⟨_, _, .subtype (BC.Subtype.mono_alpha (HasType.hctx_of_le hhw hle ht)
          Finset.subset_union_left) (hτ.mono_alpha Finset.subset_union_right)⟩
      cases hv : y.visibleChildAt e with
      | some c₁ =>
          obtain rfl : c₁ = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hv).symm.trans hc)
          have hnb : e ≠ .bot := fun he => by
            rw [he] at hv
            cases y with
            | _ => simp [Value.visibleChildAt] at hv
          exact hrec hnb (Value.toBC_forgettable_visibleChild_e2 hD hwyBC hv hf)
      | none =>
          by_cases hfs : ForgetShape y
          · exact (HasType.hctx_of_le hhw hle (Env.wfForgettableDeadForm hwf
              (π := ⟨i, Py ++ e :: Q⟩) (P₁ := Py) (e := e) (P₂ := Q) rfl
              (EnvRead.iff_bindings.mpr ⟨_, root, hb, hy⟩) hfs
              (EnvRead.iff_bindings.mpr ⟨_, root, hb, Read.append hy hr⟩) hnvQ))
          · have hev : e ≠ .var := hnv e List.mem_cons_self
            have hnb : e ≠ .bot := childAt_ne_bot hc hfs
            have hh := hf.forgetHead hD hwyBC
            rcases invisibleChild_cases_e2 hc hv hfs hev with ⟨τ_c, hps⟩ |
                ⟨a, τ_p₁, τ_c₁, β, τ_f, rfl⟩ | ⟨α, τ_p₁, β, τ_f, rfl⟩ |
                ⟨T, m, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl⟩
            · obtain ⟨β, τ'_p, hyb⟩ := pinnedStored_toBC hps
              rw [hyb] at hh
              simp only [BC.ForgetHead] at hh
              obtain ⟨Α₁, ht⟩ := pinnedStored_tie hps hwy
              exact hrec hnb (hsub ht hh.2)
            · obtain ⟨-, -, -, ht⟩ := hwy
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.toFree?_ofOpt] at hh
              exact hrec hnb (hsub ht (.mutLoan rfl hh.2.2.1 hh.2.1))
            · obtain ⟨-, -, ht⟩ := hwy
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.toFree?_ofOpt] at hh
              exact hrec hnb (hsub ht (.mutBorrow (inside := false) rfl hh.1 hh.2))
            · /- a fold (unanchored: its anchors are hidden): Forgettable-Adt's clause holds at
                 every existential instantiation, in particular at its hidden list, so the field's
                 WF tie to its own instantiated field type carries the forgettability -/
              have hζ : ζ = none := hanc.1
              obtain ⟨αs, θ₀, T_d, τf, Α₁, rfl, hd, hτf, ht, -⟩ := fold_ownField_tie hwf hm hy hζ hc
              simp only [Value.toBC, adt_args_coe, BC.ForgetHead, List.map_map, Function.comp_def,
                BC.LftVar.toFree?_ofOpt, List.map_id'] at hh
              exact hrec hnb (hsub ht (hh T_d hd m (ηs.map some) τf (List.mem_of_getElem? hτf)))

/-- **One path node of a composed mirror** (R-IMG-PATH, round 25). In the setting of `form_chain`,
    let the subject's path in the content `c` (tied to `T`) be `Pa ++ e :: Pb`, `Pa` structural,
    and `n --e--> c'` a path node (neither a PMB/CMB, nor a `ForgetShape`, nor a type-variable
    payload). Then the subject has its form in `Γ'^Ω`, or falls into a non-recursive
    `ChainResidue` row at `n`, or the child `c'` is tied to a `FieldGood` type `U` (from which
    `form_chain` recurses: `ChainResidue.step`). By the kind of `n` (`pathNode_cases`) and the
    inversion of the tie of `n`'s BC view (`nodeInvG`, round 33):
    * a fake mutable loan, a visible shared loan, a visible reserved loan or a conditional: the
      content's (taken branch's) tie; an invisible shared loan is transparent (its BC view is the
      content's);
    * an activated reserved loan or borrow: the WF tie of the content, composed with the future
      type / borrow type the tie reaches;
    * a folded value: the fold mirror (`Env.form_fold_core`) when the fold's BC view is endable;
      tied to a declared node (round 34), the field's tie to a `FieldGood` field type (an
      existential-free constructor), or the form along a visible rest (a forgettable fold), or
      `foldDecl`;
    * a kill (Subtype-Bot, -RightForget) at a fake mutable loan or visible shared loan with `Pb`
      structural: the kill-step read at the subject (`kill_form`).
    The tie of `n`'s BC view is the type `T` reads at `n` (`BC.SubtypeTF.structPath_inv`); where
    `T` leaves the structural heads above `n` at a non-`⊥` node, with valid lifetimes, the
    generic peel runs (`structPath_peelG` with `FieldGood.peelGoodIn`, round 30). -/
theorem node_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hle : BC.Ctx.Le Γ Γ')
    {ko : Bool} (hall : ko = false → Env.AllValidLifetimes Γ Ω)
    {b : Binder} {root : Value} (hm : (b, root) ∈ Ω.bindings)
    {Pc Pa Pb : PathElems} {e : PathElem} {c n c' : Value} {T : BC.Ty} {Α : BC.LftSet}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hc : Read root Pc c) (htie : HasType D Δ (Env.hctx Γ Ω) Α c T)
    (hFG : FieldGood D Δ Γ' Ω T) (hanc : c.AnchorsHidden)
    (hs : c.StructAlong Pa) (hn : Read c Pa n) (hc' : n.childAt e = some c')
    (hns : ¬ n.StructAlong [e]) (hps : ¬ ∃ τ_c, PinnedStored n c' τ_c) (hfs : ¬ ForgetShape n)
    (hev : e ≠ .var) (hnvb : ∀ e' ∈ Pb, e' ≠ .var)
    (hr' : Read c' Pb (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ ChainResidue D Δ.toBC (Env.hctx Γ' Ω) ko c T (Pa ++ e :: Pb) ∨
      ∃ Α' U, HasType D Δ (Env.hctx Γ Ω) Α' c' U ∧ FieldGood D Δ Γ' Ω U := by
  have hD := hwf.declsWf
  have hGP := FieldGood.peelGoodIn (Δ := Δ) (Γ' := Γ') (Ω := Ω) hD (Env.hctx Γ Ω)
  have hleK := Env.hctx_le_of_le (Ω := Ω) hhw hle
  have hwfc := (hwf.bindingsWf _ hm).read_at hc
  have hrn : Read root (Pc ++ Pa) n := Read.append hc hn
  have hwn := (hwf.bindingsWf _ hm).read_at hrn hD
  have hwnBC := hwn.toBC.toWF hwn.toBC_closed
  have hσc : c.toBC.Closed := hwfc.toBC_closed
  have hwσ := hwfc.toBC.toWF hσc
  have hτc : T.Closed := (BC.Subtype.closed_iff hD htie).mp hσc
  have hTF := BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie
  have hstn := Read.structAt_toBC hn hs
  have hancn : n.AnchorsHidden := hanc.read_visible (structAlong_visible_e2 hs) hn
  have hrc' : Read root (Pc ++ Pa ++ [e]) c' :=
    Read.append hrn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
  /- R-IMG-PATH `kill` (round 26): with valid lifetimes, a node whose BC view is forgettable has
     its subjects' forms (`Env.form_of_bcForgettable`). -/
  have hbcf : ko = false → (∃ Α₀ i₀, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₀ i₀ n.toBC) →
      HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p := fun hko hk => by
    obtain ⟨Α₀, i₀, hf⟩ := hk
    refine HasType.hctx_of_le hhw hle (Env.form_of_bcForgettable hwf (hall hko) hm hrn hancn hf
      (Q := e :: Pb) ?_ (Read.cons_iff.mpr ⟨c', hc', hr'⟩))
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hev
    · exact hnvb e' he'
  /- The tie of `n`'s BC view: read along the structural prefix (`BC.SubtypeTF.structPath_inv`),
     or, where `T` leaves the structural heads above `n`, the kill-steps and the peeled ties. -/
  have hpre : (HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ ChainResidue D Δ.toBC (Env.hctx Γ' Ω) ko c T (Pa ++ e :: Pb) ∨
        ∃ Α' U, HasType D Δ (Env.hctx Γ Ω) Α' c' U ∧ FieldGood D Δ Γ' Ω U) ∨
      ∃ (τu : BC.Ty) (Α₀ : BC.LftSet), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₀ n.toBC τu ∧
        FieldGood D Δ Γ' Ω τu ∧ (ko = true → BC.Ty.StructAt T (PathElems.toBCS Pa) τu) := by
    rcases BC.SubtypeTF.structPath_inv hstn hwσ hTF with
      ⟨τu, hstτ, hsub, -⟩ | ⟨Q₁, e₁, Q₂, τ₁, hQ, hst₁, hn₁⟩ | hdr
    · exact .inr ⟨τu, _, hsub, hGP.structAt hstτ hFG, fun _ => hstτ⟩
    rotate_left
    · /- a mutable borrow crossed above `n` is related to `T` only by
         Subtype-MutableBorrow-Dead-Right: with valid lifetimes its forgettability descends to `n`
         (as below a `⊥` header); otherwise the `deadRight` row -/
      obtain ⟨Α₀, i₀, hf⟩ := (BC.SubtypeTF.DeadRightAlong.toF hwσ hTF hdr).forgettable hD hwσ
        (R := []) (by simpa only [List.append_nil] using hstn)
      cases ko with
      | false => exact .inl (.inl (hbcf rfl ⟨Α₀, i₀, hf⟩))
      | true => exact .inl (.inr (.inl (.deadRight rfl hs hn ⟨Α₀, i₀, hf.mono hleK⟩ rfl)))
    · by_cases hbot : ∃ τ_b, τ₁ = .bot τ_b
      · /- `T` reads a `⊥` above `n`: Subtype-Bot's `Forgettable` at that node, read down to `n`
           (`BC.Forgettable.descend`) and to the subject (`Env.form_of_bcForgettable`); without
           valid lifetimes (`ko`), only through a loan to a structural rest
           (`forgetAt_of_structAt`). -/
        obtain ⟨τ_b, rfl⟩ := hbot
        rw [hQ] at hstn
        obtain ⟨σ₁, hσ₁, hσ₁'⟩ := BC.Ty.StructAt.split_arlShapes hstn
        rcases BC.SubtypeTF.structPath_inv hσ₁ hwσ hTF with
          ⟨τv, hstv, hsubv, -⟩ | ⟨Q₁', e', Q₂', τ₁', hQ', hst₁', hn₁'⟩ | hdr
        · have hhead : σ₁.StructHead := by
            cases hσ₁' with
            | box _ => trivial
            | tuple _ _ => trivial
            | cons _ _ => trivial
            | mutBorrow _ => trivial
          cases hstv.det hst₁
          cases hsubv with
          | bot h0 _ hf _ _ =>
              subst h0
              cases ko with
              | false =>
                  exact .inl (.inl (hbcf rfl
                    (BC.Forgettable.descend hD hσ₁'.forgetAt (hσ₁.wellFormed hwσ) hf)))
              | true =>
                  by_cases hkf : ((∃ γ, n = .fakeMutLoan γ c') ∨ ∃ ℓ α, n = .shrLoan true ℓ α c') ∧
                      c'.StructAlong Pb
                  · obtain ⟨hnk, hsP⟩ := hkf
                    have hst := Read.structAt_toBC hr' hsP
                    simp only [Value.toBC] at hst
                    rcases hnk with ⟨γ, rfl⟩ | ⟨ℓ', α, rfl⟩
                    · simp only [Value.toBC] at hσ₁'
                      exact .inl (.inl (HasType.hctx_of_le hhw hle (kill_form hD
                        (forgetAt_of_structAt hσ₁' (.mutLoan hst.forgetAt)) (hσ₁.wellFormed hwσ)
                        ⟨_, _, hf⟩)))
                    · simp only [Value.toBC] at hσ₁'
                      exact .inl (.inl (HasType.hctx_of_le hhw hle (kill_form hD
                        (forgetAt_of_structAt hσ₁' (.shrLoan hst.forgetAt)) (hσ₁.wellFormed hwσ)
                        ⟨_, _, hf⟩)))
                  · exact .inl (.inr (.inl (.pathHdr rfl hs hn hc' hns hps hfs
                      ⟨Q₁, e₁, Q₂, _, hQ, hst₁, hn₁, .inr ⟨rfl, hkf⟩⟩)))
          | _ => exfalso; simp_all [BC.Ty.StructHead]
        · subst hQ'
          exact absurd (BC.Ty.StructAt.prefix_structHead hst₁ hst₁') hn₁'
        · /- as the `DeadRightAlong` case of `hpre` above, at the prefix `Q₁` -/
          obtain ⟨Α₀, i₀, hf⟩ :=
            (BC.SubtypeTF.DeadRightAlong.toF hwσ hTF hdr).forgettable hD hwσ hstn
          cases ko with
          | false => exact .inl (.inl (hbcf rfl ⟨Α₀, i₀, hf⟩))
          | true => exact .inl (.inr (.inl (.deadRight rfl hs hn ⟨Α₀, i₀, hf.mono hleK⟩ rfl)))
      · /- R-IMG-HDR above `n` (rounds 27, 30): without valid lifetimes, the residue; with them,
           the generic peel through field types (`structPath_peelG`, `FieldGood.peelGoodIn`): `n`
           is tied to a `FieldGood` type (`nodeInvG` below; round 33), or a node above it is
           forgettable (read down to `n` and to the subject), or the residue: a node above `n`
           forgettable only in `Γ'^Ω`. -/
        have hnb : ∀ τ_b, τ₁ ≠ .bot τ_b := fun τ_b h => hbot ⟨τ_b, h⟩
        cases ko with
        | true =>
            exact .inl (.inr (.inl (.pathHdr rfl hs hn hc' hns hps hfs
              ⟨Q₁, e₁, Q₂, τ₁, hQ, hst₁, hn₁, .inl ⟨hnb, rfl⟩⟩)))
        | false =>
            rcases structPath_peelG hGP _ hstn hwσ hTF hFG with
              ⟨Α', V, hV, hgV⟩ | ⟨Q₃, Q₄, σ₃, hQ₃, hσ₃, Α₀, i₀, hf⟩ |
                ⟨Q₃, e₃, Q₄, σ₃, Α', V, hQ₃, hσ₃, hV, hF⟩
            · exact .inr ⟨V, Α', hV, hgV, nofun⟩
            · rw [hQ₃] at hstn
              obtain ⟨σ₂, hσ₂, hσ₂'⟩ := BC.Ty.StructAt.split_arlShapes hstn
              cases hσ₂.det hσ₃
              exact .inl (.inl (hbcf rfl
                (BC.Forgettable.descend hD hσ₂'.forgetAt (hσ₂.wellFormed hwσ) hf)))
            · have hFσ : BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α' false σ₃ :=
                .subtype (BC.Subtype.mono hleK hV.toSubtype) (hF.mono_alpha (Finset.empty_subset _))
              /- Row (a) (rounds 32, 34): `σ₃`'s forgettability in `Γ'^Ω` descends structurally to
                 `n`, then along the rest through BC-visible children and the contents of
                 PMB/CMB and activated reserved nodes (`bcForgettable_descend_e2`); no LLBCα
                 transport is needed. Only a fold's field on the rest is left. -/
              rw [hQ₃] at hstn
              obtain ⟨σ₂, hσ₂, hσ₂'⟩ := BC.Ty.StructAt.split_arlShapes hstn
              cases hσ₂.det hσ₃
              obtain ⟨Α₄, i₄, hfn⟩ :=
                BC.Forgettable.descend hD hσ₂'.forgetAt (hσ₂.wellFormed hwσ) hFσ
              have hrm : Read n (e :: Pb) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
                Read.cons_iff.mpr ⟨c', hc', hr'⟩
              obtain ⟨ib, hbi⟩ := List.mem_iff_getElem?.mp hm
              exact .inl (.inl (bcForgettable_descend_e2 hwf hhw hle hbi (e :: Pb) hrn hfn hancn
                (fun e' he' => (List.mem_cons.mp he').elim (fun h => h ▸ hev) (hnvb e')) hrm))
  rcases hpre with hres | ⟨τu, Α₀, hsub, hGu, hstK⟩
  · exact hres
  have hinv := nodeInvG hGP (fun _ _ _ h => h.ifThenElse hD)
    (fun _ _ _ _ _ h => h.resLoanContent hD) τu hsub hGu
  have hkill : (∃ Α₀ i₀, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₀ i₀ n.toBC) →
      (BC.SubtypeInvNodes.BotOrLoan τu ∨ (∃ a p c, τu = BC.Ty.mutBorrow a p c) ∨
          ∃ a t, τu = BC.Ty.shrBorrow a t) →
      ((¬ ∃ γ, n = .fakeMutLoan γ c') ∧ (¬ ∃ ℓ α, n = .shrLoan true ℓ α c') ∨
        ¬ c'.StructAlong Pb) →
      HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ ChainResidue D Δ.toBC (Env.hctx Γ' Ω) ko c T (Pa ++ e :: Pb) :=
    fun hk hbl hcond => by
      cases ko with
      | false => exact .inl (hbcf rfl hk)
      | true => exact .inr (.kill rfl hs hn hc' hns hps hfs (hstK rfl) hbl hcond rfl)
  have hrefl : HasType D Δ (Env.hctx Γ Ω) ∅ c' c'.toBC := .reflOld rfl
  rcases pathNode_cases hc' hns hps hfs hev with ⟨γ, rfl, rfl⟩ | ⟨vis, ℓ', α, rfl, rfl⟩ |
      ⟨ℓ', α₀', α, τ_p₁, vis, β₀, β, τ_f, τs, rfl, rfl⟩ | ⟨s, bb, τ_i_0, τ, rfl, rfl⟩ |
      ⟨a, τ_p₁, τ_c₁, β, τ_f, rfl, rfl⟩ | ⟨α, τ'_p, β, τ_f, rfl, rfl⟩ |
      ⟨T', m, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hk⟩
  · -- a fake mutable loan: its content's tie, or the kill-step
    simp only [Value.toBC] at hinv hwnBC
    rcases hinv.1 _ _ rfl with ht | ⟨hk, hbl⟩
    · exact .inr (.inr (tie_stepG hrefl ht))
    · by_cases hsP : c'.StructAlong Pb
      · have hst := Read.structAt_toBC hr' hsP
        simp only [Value.toBC] at hst
        exact .inl (HasType.hctx_of_le hhw hle (kill_form hD (.mutLoan hst.forgetAt) hwnBC hk))
      · exact (hkill (by simpa only [Value.toBC] using hk) hbl (.inr hsP)).imp_right .inl
  · cases vis with
    | true =>
        -- a visible shared loan: its content's tie, or the kill-step
        simp only [Value.toBC] at hinv hwnBC
        rcases hinv.2.1 _ _ rfl with ht | ⟨hk, hbl⟩
        · exact .inr (.inr (tie_stepG hrefl ht))
        · by_cases hsP : c'.StructAlong Pb
          · have hst := Read.structAt_toBC hr' hsP
            simp only [Value.toBC] at hst
            exact .inl (HasType.hctx_of_le hhw hle
              (kill_form hD (.shrLoan hst.forgetAt) hwnBC hk))
          · exact (hkill (by simpa only [Value.toBC] using hk) hbl (.inr hsP)).imp_right .inl
    | false =>
        -- an invisible shared loan: BC sees its content
        simp only [Value.toBC] at hsub
        exact .inr (.inr ⟨_, τu, hsub.toSubtype, hGu⟩)
  · -- a visible reserved loan: its content's tie
    simp only [Value.toBC] at hinv hwnBC
    rcases hinv.2.2.2.1 _ _ _ _ _ rfl with ⟨ht | ⟨Α₂, e₂, hce, hfe⟩, -⟩ | ⟨hk, hbl⟩
    · exact .inr (.inr (tie_stepG hrefl ht))
    · cases ko with
      | true => exact .inr (.inl (.rlLeft rfl hs hn rfl))
      | false =>
          /- Subtype-ReservedLoan-Left: the content is below `e₂`, which the forgettability of
             `&∅ mut (τ_p | e₂)` makes forgettable inside (round 26). -/
          have hwc'v := (hwf.bindingsWf _ hm).read_at hrc'
          have hwc' := hwc'v.toBC.toWF hwc'v.toBC_closed
          obtain ⟨hcp, -, hwp, -, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwnBC
          have hwm : (BC.Ty.mutBorrow none τ_p₁ e₂).WellFormed D Δ.toBC :=
            BC.Ty.WellFormed.mutBorrow_iff.mpr
              ⟨.trans hcp (hce.wf_compat hD hwc'), hwp, hce.wf_fwd hD hwc', trivial⟩
          have hh := hfe.forgetHead hD hwm
          simp only [BC.ForgetHead] at hh
          exact .inl (HasType.hctx_of_le hhw hle (Env.form_of_bcForgettable hwf (hall rfl) hm
            hrc' (hancn.childAt_e2 hc' (childAt_ne_bot hc' hfs))
            (BC.Forgettable.subtype hce hh.2.change_alpha_inside) hnvb hr'))
    · exact (hkill (by simpa only [Value.toBC] using hk) hbl (.inl ⟨nofun, nofun⟩)).imp_right
        .inl
  · -- a conditional: the taken branch's tie
    cases bb with
    | true =>
        simp only [Value.toBC, if_true] at hinv
        rcases hinv.2.2.1 _ _ _ rfl with ⟨ht, -⟩ | ⟨hk, hbl⟩
        · exact .inr (.inr (tie_stepG hrefl ht))
        · exact (hkill (by simpa only [Value.toBC, if_true] using hk) hbl
            (.inl ⟨nofun, nofun⟩)).imp_right .inl
    | false =>
        simp only [Value.toBC, Bool.false_eq_true, if_false] at hinv
        rcases hinv.2.2.1 _ _ _ rfl with ⟨-, ht⟩ | ⟨hk, hbl⟩
        · exact .inr (.inr (tie_stepG hrefl ht))
        · exact (hkill (by simpa only [Value.toBC, Bool.false_eq_true, if_false] using hk) hbl
            (.inl ⟨nofun, nofun⟩)).imp_right .inl
  · -- an activated reserved loan: the content's WF tie against `⌊β mut τ_f⌋`, composed
    obtain ⟨-, -, -, htieC⟩ := hwn
    simp only [Value.toBC] at hinv
    rcases hinv.2.2.2.1 _ _ _ _ _ rfl with ⟨-, ht⟩ | ⟨hk, hbl⟩
    · exact .inr (.inr (tie_stepG htieC ht))
    · exact (hkill (by simpa only [Value.toBC] using hk) hbl (.inl ⟨nofun, nofun⟩)).imp_right
        .inl
  · -- an activated reserved borrow: the content's WF tie against `&β mut (τ_f | τ'_p)`, composed
    obtain ⟨-, -, htieC⟩ := hwn
    simp only [Value.toBC] at hinv
    rcases hinv.2.2.2.2.1 _ _ _ _ rfl with ht | ⟨hk, hbl⟩
    · exact .inr (.inr (tie_stepG htieC ht))
    · exact (hkill (by simpa only [Value.toBC] using hk) hbl (.inl ⟨nofun, nofun⟩)).imp_right
        .inl
  · -- a folded value: the fold mirror when tied reflexively
    have hζ : ζ = none := hancn.1
    obtain ⟨αs', hσ⟩ : ∃ αs', (Value.adt T' m false hdr τs vs ηs ζ φ).toBC = .adt T' αs' τs := by
      cases hdr with
      | none => exact ⟨[], by simp only [Value.toBC]⟩
      | some h =>
          obtain ⟨αs, θ₀⟩ := h
          exact ⟨αs.map BC.LftVar.ofOpt, by simp only [Value.toBC, adt_args_coe]⟩
    /- a fold tied to a declared non-variable node of a field type (rounds 33, 34): a forgettable
       fold carries its BC forgettability to the subject (`bcForgettable_descend_e2`); an
       existential-free constructor ties the field to a `FieldGood` type (below); otherwise
       `foldDecl` -/
    have hforg : (∃ Α i, BC.Forgettable D Δ.toBC (Env.hctx Γ' Ω) Α i
          (Value.adt T' m false hdr τs vs ηs ζ φ).toBC) →
        HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨
          ChainResidue D Δ.toBC (Env.hctx Γ' Ω) ko c T (Pa ++ .field k :: Pb) ∨
          ∃ Α' U, HasType D Δ (Env.hctx Γ Ω) Α' c' U ∧ FieldGood D Δ Γ' Ω U :=
      fun ⟨Α₁, i₁, hσf⟩ => by
        obtain ⟨ib, hbi⟩ := List.mem_iff_getElem?.mp hm
        exact .inl (bcForgettable_descend_e2 hwf hhw hle hbi (.field k :: Pb) hrn hσf hancn
          (fun e' he' => (List.mem_cons.mp he').elim (fun h => h ▸ hev) (hnvb e'))
          (Read.cons_iff.mpr ⟨c', hc', hr'⟩))
    have hexs : ∀ V, (∃ Α', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α'
        (Value.adt T' m false hdr τs vs ηs ζ φ).toBC V) → DeclNode V →
        (∀ T_d, D.HasTypeDecl T' T_d → T_d.ctorExists m ≠ []) →
        HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨
          ChainResidue D Δ.toBC (Env.hctx Γ' Ω) ko c T (Pa ++ .field k :: Pb) ∨
          ∃ Α' U, HasType D Δ (Env.hctx Γ Ω) Α' c' U ∧ FieldGood D Δ Γ' Ω U :=
      fun V ⟨Α', hV⟩ hDV hne =>
        .inr (.inl (.foldDecl rfl hs hn hk ⟨Α', BC.Subtype.mono hleK hV⟩ hDV hne))
    rcases hinv.2.2.2.2.2 _ _ _ hσ with hGσ | ⟨hkf, hbl⟩ | ⟨V, Α₃, hσV, hGV, hV⟩
    · rcases hGσ.view hD with ⟨hen, -, hl⟩ |
          ⟨T₀, T_d₀, m', αs₀, τs₀, g, K₀, i₀, Α₀', -, -, -, -, -, hv, heqV⟩
      · rcases Env.form_fold_core hwf hhw hle hm hrn hζ hen hl
            hk hr' with hf | hres
        · exact .inl hf
        · exact .inr (.inl (.fold rfl hs hn hk hres))
      · have hDV : DeclNode (Value.adt T' m false hdr τs vs ηs ζ φ).toBC :=
          ⟨T_d₀, m', _, τs₀, g, hv, heqV⟩
        rw [hσ] at hGσ
        rcases FieldGood.adt hD hGσ with hFσ | hfg
        · exact hforg ⟨_, _, by rw [hσ]; exact hFσ⟩
        · obtain ⟨αs, θ₀, T_d, τf, Α, rfl, hd, hτf, htie, hηe⟩ :=
            fold_ownField_tie hwf hm hrn hζ hk
          by_cases hex : T_d.ctorExists m = []
          · obtain rfl := hηe hex
            simp only [Value.toBC, adt_args_coe, BC.Ty.adt.injEq, true_and, and_true] at hσ
            exact .inr (.inr ⟨Α, τf, htie,
              hfg T_d m k τf αs hσ.symm hd hex
                (by simpa [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] using hτf)⟩)
          · exact hexs _ ⟨∅, .reflOld rfl⟩ hDV fun T_d' hd' => (hd.unique hd') ▸ hex
    · exact (hkill hkf hbl (.inl ⟨nofun, nofun⟩)).imp_right .inl
    · rcases hV with ⟨αs'', τs', rfl⟩ | ⟨n', τs', υs, rfl⟩
      · rcases hGV.view hD with ⟨hVe, hVw, hVh⟩ |
            ⟨T₀, T_d₀, m', αs₀, τs₀, g, K₀, i₀, Α₀', -, -, -, -, -, hv, heqV⟩
        · rw [hσ] at hσV
          rcases fold_adt_tie hwf hhw hle hm hrn hζ hk hr' hσ hσV hVe hVw hVh with
            hf | ⟨αs', -, hres⟩
          · exact .inl hf
          · exact .inr (.inl (.foldVia rfl hs hn hk hres))
        · have hDV : DeclNode (BC.Ty.adt T' αs'' τs') := ⟨T_d₀, m', _, τs₀, g, hv, heqV⟩
          have hσV₀ := hσV.toSubtype
          rcases FieldGood.adt hD hGV with hFV | hfg
          · exact hforg ⟨Α₃, false, .subtype (BC.Subtype.mono hleK hσV₀)
              (hFV.mono_alpha (Finset.empty_subset _))⟩
          · rw [hσ] at hσV
            obtain ⟨αs, θ₀, αsF, rfl, rfl, hfs⟩ := fold_adt_fields hwf hm hrn hζ hσ hσV
            obtain ⟨αs₁, θ₁, T_d, τf, Α, heq, hd, hτf, htie, hηe⟩ :=
              fold_ownField_tie hwf hm hrn hζ hk
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
            by_cases hex : T_d.ctorExists m = []
            · obtain rfl := hηe hex
              obtain ⟨hk₁, rfl⟩ := List.getElem?_eq_some_iff.mp hτf
              have hk₂ : k < (T_d.fieldTypesExists m αsF τs' (List.map some [])).length := by
                simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk₁
              obtain ⟨Α', hf'⟩ := hfs T_d hd k hk₁ hk₂
              exact .inr (.inr ⟨Α ∪ Α', _,
                BC.Subtype.trans (BC.Subtype.mono_alpha htie Finset.subset_union_left)
                  (BC.Subtype.mono_alpha hf' Finset.subset_union_right),
                hfg T_d m k _ αsF rfl hd hex
                  (by simp [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex])⟩)
            · exact hexs _ ⟨Α₃, hσV₀⟩ hDV fun T_d' hd' => (hd.unique hd') ▸ hex
      · rw [hσ] at hσV
        obtain ⟨Α', U, hU, hmem⟩ := fold_adtStruct_tie hwf hm hrn hζ hk hσ hσV
        exact .inr (.inr ⟨Α', U, hU, FieldGood.cons hD hGV hmem⟩)

/-- **The composed mirror** (R-IMG-NEST, R-IMG-PATH). In a state `Ω` well formed in `Γ` with
    `hidden_wf`, and a weakening `Γ'` of `Γ`, let a content `c` with hidden anchors, read at `Pc` in
    a binding `root`, be tied to a BC type `T` (`Γ'^Ω ⊢ c : T`) that is `FieldGood` (round 33:
    endable in `Γ'`, well formed and naming no hidden lifetime outside its layout annotations, or a
    declared non-variable node of a field type of a non-pending ADT type). A dead plain mutable borrow read
    along `P` in `c` (`π.projs = Pc ++ P`, entering no type-variable payload) has its form in
    `Γ'^Ω`, or falls into a `ChainResidue`. (Round 9: stated in a weakening `Γ'` and over
    `lifetimes`, with the mirror transfer `DeadFormsImage.MirrorTransfer.hctx_nl`. Round 25: any
    binding, and the path nodes are composed too, `node_tie`, by recursion on the length of `P`.) -/
theorem form_chain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hle : BC.Ctx.Le Γ Γ')
    {ko : Bool} (hall : ko = false → Env.AllValidLifetimes Γ Ω) {π : Path}
    {b : Binder} {root : Value} (hb : Ω.bindings[π.pos]? = some (b, root))
    (hnv : ∀ e ∈ π.projs, e ≠ .var) {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} :
    ∀ (P : PathElems) {Pc : PathElems} {c : Value} {T : BC.Ty} {Α : BC.LftSet},
      π.projs = Pc ++ P → Read root Pc c → HasType D Δ (Env.hctx Γ Ω) Α c T →
      FieldGood D Δ Γ' Ω T → c.AnchorsHidden →
      Read c P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ ChainResidue D Δ.toBC (Env.hctx Γ' Ω) ko c T P
  | P, Pc, c, T, Α, hπ, hc, htie, hFG, hanc, hr => by
    have hD := hwf.declsWf
    have hm := List.mem_of_getElem? hb
    have hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live := fun z hz hl =>
      hhw.not_live z hz (BC.Ctx.Le.mem_live_of_live hle hl)
    have hwfc := (hwf.bindingsWf _ hm).read_at hc
    have hG := FieldGood.peelGood (Δ := Δ) (Γ' := Γ') (Ω := Ω) hD
    rcases read_struct_or_stop hr with hs | ⟨Pa, e, Pb, n, c', hP, hs, hn, hc', hr', hns⟩
    · /- R-IMG-HDR (rounds 27, 29, 30): the generic peel (`structPath_peelG`) with the targets
         `FieldGood`: the `…-Right` rules are peeled, a forgettable node gives the kill-step, a
         Subtype-Cons-Adt tie to a non-forgettable (so non-pending) endable ADT type, or to a
         declared ADT node of a field type, is followed into the field. Nothing is left. -/
      have hst := Read.structAt_toBC hr hs
      simp only [Value.toBC] at hst
      have hσc : c.toBC.Closed := hwfc.toBC_closed
      have hwσ : c.toBC.WellFormed D Δ.toBC := hwfc.toBC.toWF hσc
      have htieL := HasType.hctx_of_le hhw hle htie
      have hτc : T.Closed := (BC.Subtype.closed_iff hD htieL).mp hσc
      rcases structPath_peelG hG (PathElems.toBCS P) hst hwσ
          (BC.Subtype.toTransFreeRec hD hwσ hσc hτc htieL) hFG with
        ⟨Α', V, hV, hgV⟩ | ⟨Q₁, Q₂, σ₁, hQ, hσ₁, Α₀, i₀, hf⟩ | ⟨-, -, -, -, -, -, -, -, -, hR⟩
      · exact .inl (mirror_nodeG hG (fun _ _ _ h hβ => h.dead hD hX hβ) hD (hst.wellFormed hwσ)
          hV hgV)
      · rw [hQ] at hst
        obtain ⟨σ₂, hσ₂, hσ₂'⟩ := BC.Ty.StructAt.split_arlShapes hst
        cases hσ₂.det hσ₁
        have h := BC.Forgettable.forgetAt_kill hD hσ₂'.forgetAt rfl (hσ₁.wellFormed hwσ) hf
        simp only [BC.LftVar.toFree?, BC.LftCtx.killOpt] at h
        exact .inl h
      · exact hR.elim
    · have hrn : Read root (Pc ++ Pa) n := Read.append hc hn
      by_cases hps : ∃ τ_c, PinnedStored n c' τ_c
      · obtain ⟨τ_c, hps⟩ := hps
        by_cases hmb : ∃ β' P' C,
            BC.Ty.StructAt T (PathElems.toBCS Pa) (.mutBorrow β' P' C)
        · obtain ⟨β', P', C, hstT⟩ := hmb
          have hσc : c.toBC.Closed := hwfc.toBC_closed
          have hwσ := hwfc.toBC.toWF hσc
          have hτc : T.Closed := (BC.Subtype.closed_iff hD htie).mp hσc
          have hTF := BC.Subtype.toTransFreeRec hD hwσ hσc hτc htie
          have hstn := Read.structAt_toBC hn hs
          obtain ⟨β, τ'_p, hnb⟩ := pinnedStored_toBC hps
          rw [hnb] at hstn
          /- the stored current below the current `T` reads, or (a Subtype-MutableBorrow-Dead-Right
             step at or above `n`) `n`'s BC view forgettable in the tie context -/
          have hC : (∃ Α', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' τ_c C) ∨
              ∃ Α₀ i₀, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₀ i₀ n.toBC := by
            rcases BC.SubtypeTF.structPath_inv hstn hwσ hTF with ⟨τu, hstτ, hsub, -⟩ |
                ⟨Q₁, e₁, Q₂, τ₁, hQ, hst₁, hn₁⟩ | hdr
            · cases hstτ.det hstT
              rcases subtypeTF_mutBorrow_cur hsub with hC | ⟨-, hf⟩
              · exact .inl hC
              · exact .inr ⟨_, _, by rw [hnb]; exact hf⟩
            · rw [hQ] at hstT
              exact absurd (BC.Ty.StructAt.prefix_structHead hstT hst₁) hn₁
            · obtain ⟨Α₀, i₀, hf⟩ := (BC.SubtypeTF.DeadRightAlong.toF hwσ hTF hdr).forgettable
                hD hwσ (R := []) (by simpa only [List.append_nil] using hstn)
              exact .inr ⟨Α₀, i₀, by rw [hnb]; exact hf⟩
          rcases hC with hC | ⟨Α₀, i₀, hf⟩
          rotate_left
          · cases ko with
            | false =>
                have hancn : n.AnchorsHidden := hanc.read_visible (structAlong_visible_e2 hs) hn
                exact .inl (HasType.hctx_of_le hhw hle (Env.form_of_bcForgettable hwf (hall rfl) hm
                  hrn hancn hf (Q := e :: Pb) (fun e' he' => hnv e' (by
                    rw [hπ, hP]
                    exact List.mem_append_right _ (List.mem_append_right _ he')))
                  (Read.cons_iff.mpr ⟨c', hc', hr'⟩)))
            | true =>
                exact .inr (.deadRight hP hs hn
                  ⟨Α₀, i₀, hf.mono (Env.hctx_le_of_le (Ω := Ω) hhw hle)⟩ rfl)
          obtain ⟨Α₂, hC⟩ := hC
          obtain ⟨Α₁, htie'⟩ := pinnedStored_tie hps ((hwf.bindingsWf _ hm).read_at hrn)
          have htie'' : HasType D Δ (Env.hctx Γ Ω) (Α₁ ∪ Α₂) c' C :=
            BC.Subtype.trans
              (BC.Subtype.mono_alpha htie' Finset.subset_union_left)
              (BC.Subtype.mono_alpha hC Finset.subset_union_right)
          have hFC : FieldGood D Δ Γ' Ω C := (hG.structAt hstT hFG).mutBorrow hD
          have hrc' : Read root (Pc ++ Pa ++ [e]) c' :=
            Read.append hrn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
          have hanc' : c'.AnchorsHidden :=
            (hanc.read_visible (structAlong_visible_e2 hs) hn).childAt_e2 hc'
              (childAt_ne_bot hc' (pinnedStored_not_forget hps))
          rcases form_chain hwf hhw hle hall hb hnv Pb (by simp [hπ, hP]) hrc' htie'' hFC hanc'
              hr' with
              hf | hres
          · exact .inl hf
          · exact .inr (.nest hP hs hn hc' hps hstT hres)
        · exact .inr (.pinHdr hP hs hn hc' hps fun β' P' C h => hmb ⟨β', P', C, h⟩)
      · by_cases hfs : ForgetShape n
        · have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
            rw [hπ]
            exact Read.append hc hr
          exact .inl (HasType.hctx_of_le hhw hle
            (Env.wfForgettableDeadForm hwf (P₁ := Pc ++ Pa) (e := e) (P₂ := Pb)
            (by rw [hπ, hP, List.append_assoc]) (EnvRead.iff_bindings.mpr ⟨_, root, hb, hrn⟩) hfs
            (EnvRead.iff_bindings.mpr ⟨_, root, hb, hrr⟩)
            (fun e' he' => hnv e' (by
              rw [hπ, hP]
              exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ he'))))))
        · have hev : e ≠ .var := hnv e (by
            rw [hπ, hP]
            exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
          have hnvb : ∀ e' ∈ Pb, e' ≠ .var := fun e' he' => hnv e' (by
            rw [hπ, hP]
            exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ he')))
          rcases node_tie hwf hhw hle hall hm hc htie hFG hanc hs hn hc' hns hps hfs hev
              hnvb hr' with
            hf | hres | ⟨Α', U, htie', hGU⟩
          · exact .inl hf
          · rw [hP]
            exact .inr hres
          · have hrc' : Read root (Pc ++ Pa ++ [e]) c' :=
              Read.append hrn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
            have hanc' : c'.AnchorsHidden :=
              (hanc.read_visible (structAlong_visible_e2 hs) hn).childAt_e2 hc'
                (childAt_ne_bot hc' hfs)
            rcases form_chain hwf hhw hle hall hb hnv Pb (by simp [hπ, hP]) hrc' htie' hGU
                hanc' hr' with hf | hres
            · exact .inl hf
            · exact .inr (.step hP hs hn hc' hns hres)
  termination_by P => P.length
  decreasing_by
    · simp only [hP, List.length_append, List.length_cons]
      omega
    · simp only [hP, List.length_append, List.length_cons]
      omega

/-- **The residue of the composed mirror from the root** for a subject read along `P` in a named
    current-frame binding `root`, `P` not BC-visible, `Pa` being the BC-visible prefix of `P` before
    its first non-visible step `n --e--> c'`:
    * `arl` (round 19): `n` is an activated reserved loan whose content is a fake mutable loan
      entered along a structural path; its content's mirror (`Env.form_arl_at`) leaves the R-IMG-HDR
      or R-IMG-ARLH row of `Env.ArlImageResidue`;
    * `arlChain` (round 25): `n` is an activated reserved loan whose content is not such, tied to
      `⌊β mut τ_f⌋` (the WF clause, endable by Endable-ReservedLoan), and the subject falls into a
      `ChainResidue` of the content against it;
    * `fold` (round 18): `n` is a folded value; the fold mirror at the field (`Env.form_fold_at`)
      leaves `Env.FoldImageResidue`;
    * `arb` (round 18): `n` is an activated reserved borrow, whose content is tied to the mirror
      `&β mut (τ_f | τ'_p)` of its BC view (`form_chain`), and the subject falls into a
      `ChainResidue` of the content against it;
    * `chain`: `n` is a PMB/CMB with stored type `τ_c`, and the subject falls into a
      `ChainResidue` of the content `c'` against `τ_c` along the rest `Pb`.
    A `⊥`/VML/`RL(false)`/CRL `n` is no residue (its WF `Forgettable`). The former case `stop`
    (R-IMG-NEST, top: any other `n`) is gone (round 25): every other node is entered visibly, or by
    a type-variable step, excluded (`pathNode_cases`). The former case `hid`
    (R-IMG-HID: `τ_c` names a hidden lifetime) is gone (round 9): `hidden_wf` makes the BC view of
    the named binding, hence `τ_c`, free of hidden lifetimes outside its layout annotations, which is
    all the mirror transfer needs (`DeadFormsImage.MirrorTransfer.hctx_nl`). -/
inductive NestResidueG (D : BC.DeclCtx) (Δb : BC.TyVarCtx) (K : LftCtx) (ko : Bool) (Ω : Env) (root : Value) (P : PathElems) :
    Prop where
  | arl {Pa Pb : PathElems} {n c' : Value} {a β : Option Lifetime} {τ_p₁ τ_c₁ τ_f : BC.Ty} :
      P = Pa ++ .loan :: Pb → root.VisibleAlong Pa → Read root Pa n →
      n = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c' →
      (∃ γ v P', c' = .fakeMutLoan γ v ∧ Pb = .loan :: P' ∧ v.StructAlong P' ∧
        (DeadFormsImage.MirrorResidue τ_f (PathElems.toBCS P') ∨ DeadFormsImage.LoanHeaded τ_f)) →
      NestResidueG D Δb K ko Ω root P
  | arlChain {Pa Pb : PathElems} {n c' : Value} {a β : Option Lifetime}
      {τ_p₁ τ_c₁ τ_f : BC.Ty} :
      P = Pa ++ .loan :: Pb → root.VisibleAlong Pa → Read root Pa n →
      n = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c' →
      (¬ ∃ γ v P', c' = .fakeMutLoan γ v ∧ Pb = .loan :: P' ∧ v.StructAlong P') →
      ChainResidue D Δb K ko c' (.mutLoan (BC.LftVar.ofOpt β) τ_f) Pb → NestResidueG D Δb K ko Ω root P
  | fold {Pa Pb : PathElems} {k : Nat} {n c' : Value} {T : String} {m : Nat}
      {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
      {ζ : Option Lifetime} {φ : Bool} :
      P = Pa ++ .field k :: Pb → root.VisibleAlong Pa → Read root Pa n →
      n = .adt T m false hdr τs vs ηs ζ φ → vs[k]? = some c' →
      Env.FoldImageResidue D T m hdr τs ηs k c' Pb → NestResidueG D Δb K ko Ω root P
  | arb {Pa Pb : PathElems} {e : PathElem} {n c' : Value} {α β : Option Lifetime}
      {τ'_p τ_f : BC.Ty} :
      P = Pa ++ e :: Pb → root.VisibleAlong Pa → Read root Pa n → n.childAt e = some c' →
      n = .activatedResBorrow α τ'_p β τ_f c' →
      ChainResidue D Δb K ko c' (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_p) Pb → NestResidueG D Δb K ko Ω root P
  | chain {Pa Pb : PathElems} {e : PathElem} {n c' : Value} {τ_c : BC.Ty} :
      P = Pa ++ e :: Pb → root.VisibleAlong Pa → Read root Pa n → n.childAt e = some c' →
      PinnedStored n c' τ_c → ChainResidue D Δb K ko c' τ_c Pb → NestResidueG D Δb K ko Ω root P

/-- **The form of a non-visible named subject** (R-IMG-NEST, R-IMG-PATH, round 8; R-IMG-HID closed,
    round 9). In a state `Ω` well formed in `Γ` with `hidden_wf`, and a weakening `Γ'` of `Γ` in
    which `Ω.toBC` is endable, a dead plain mutable borrow at a non-BC-visible position of a named
    current-frame binding, its path entering no type-variable payload, has its form in `Γ'^Ω`, or
    falls into a `NestResidueG` (at `ko`). -/
theorem form_nestedG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hle : BC.Ctx.Le Γ Γ')
    {ko : Bool} (hall : ko = false → Env.AllValidLifetimes Γ Ω)
    (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC) {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hnv : ∀ e ∈ π.projs, e ≠ .var) (hr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hnvis : ¬ root.VisibleAlong π.projs) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ NestResidueG D Δ.toBC (Env.hctx Γ' Ω) ko Ω root π.projs := by
  have hD := hwf.declsWf
  have hm := List.mem_of_getElem? hb
  rcases read_visible_or_stop hr with hvis | ⟨Pa, e, Pb, n, c', hP, hvis, hn, hc', hr', hns⟩
  · exact absurd hvis hnvis
  · by_cases hps : ∃ τ_c, PinnedStored n c' τ_c
    · obtain ⟨τ_c, hps⟩ := hps
      have hen := DeadFormsImage.endable_of_visible Pa root
        (hE _ _ (DeadFormsImage.mem_toBC_of_named_cur hb hcur)) hvis hn
      obtain ⟨β, τ'_p, hnb⟩ := pinnedStored_toBC hps
      have hsubN : n.toBC.lifetimes ⊆ root.toBC.lifetimes := Read.toBC_lifetimes_subset hn hvis
      rw [hnb] at hen hsubN
      have hwn := (hwf.bindingsWf _ hm).read_at hn
      obtain ⟨Α₁, htie⟩ := pinnedStored_tie hps hwn
      /- `hidden_wf`: the named binding's BC view, hence `τ_c`, names no hidden lifetime outside
         its layout annotations (R-IMG-HID). -/
      have hτ : ∀ z ∈ Ω.hidden, z ∉ τ_c.lifetimes := fun z hz hl => by
        have h0 := hhw.2.2.1 x root hm
        have hzm : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hsubN (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inr hl)⟩
        rw [h0] at hzm
        exact absurd hzm (Finset.notMem_empty z)
      rcases form_chain hwf hhw hle hall hb hnv Pb (Pc := Pa ++ [e]) (by simp [hP])
          (Read.append hn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩))
          htie (.endable (endable_mutBorrow_cur hen) (pinnedStored_wf hps hwn) hτ)
          ((Value.AnchorsHidden.read_visible (hhw.2.2.2 _ root hm) hvis hn).childAt_e2 hc'
            (childAt_ne_bot hc' (pinnedStored_not_forget hps))) hr' with hf | hres
      · exact .inl hf
      · exact .inr (.chain hP hvis hn hc' hps hres)
    · by_cases hfs : ForgetShape n
      · exact .inl (HasType.hctx_of_le hhw hle (Env.wfForgettableDeadForm hwf (P₁ := Pa) hP
          (EnvRead.iff_bindings.mpr ⟨_, root, hb, hn⟩) hfs
          (EnvRead.iff_bindings.mpr ⟨_, root, hb, hr⟩)
          (fun e' he' => hnv e' (by
            rw [hP]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ he')))))
      · by_cases harb : ∃ α τ'_q β τ_f, n = .activatedResBorrow α τ'_q β τ_f c'
        · obtain ⟨α, τ'_q, β, τ_f, rfl⟩ := harb
          have hen := DeadFormsImage.endable_of_visible Pa root
            (hE _ _ (DeadFormsImage.mem_toBC_of_named_cur hb hcur)) hvis hn
          have hsubN : (Value.activatedResBorrow α τ'_q β τ_f c').toBC.lifetimes ⊆
              root.toBC.lifetimes := Read.toBC_lifetimes_subset hn hvis
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hen hsubN
          obtain ⟨hpq, hdq⟩ := BC.Ty.Endable_resBorrow.mp hen
          have hendT : (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_q).Endable D Δ.toBC Γ' :=
            BC.Ty.Endable_mutBorrow.mpr ⟨hdq, hpq⟩
          obtain ⟨hwBC, -, htie⟩ := (hwf.bindingsWf _ hm).read_at hn
          simp only [BC.LftVar.monadLift_eq_ofOpt] at hwBC htie
          obtain ⟨hcp, hqw, hfw, -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwBC
          have hTw : (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_q).WellFormed D Δ.toBC :=
            BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp.symm, hfw, hqw, hβc⟩
          have hτ : ∀ z ∈ Ω.hidden,
              z ∉ (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_q).lifetimes := fun z hz hl => by
            have h0 := hhw.2.2.1 x root hm
            have hzm : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
              Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hsubN (by
                simp only [BC.Ty.lifetimes, Finset.mem_union] at hl ⊢
                rcases hl with (hl | hl) | hl
                · exact .inl (.inr hl)
                · exact .inr hl
                · exact .inl (.inl (.inr hl)))⟩
            rw [h0] at hzm
            exact absurd hzm (Finset.notMem_empty z)
          rcases form_chain hwf hhw hle hall hb hnv Pb (Pc := Pa ++ [e]) (by simp [hP])
              (Read.append hn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩))
              htie (.endable hendT hTw hτ)
              ((Value.AnchorsHidden.read_visible (hhw.2.2.2 _ root hm) hvis hn).childAt_e2 hc'
                (childAt_ne_bot hc' hfs)) hr' with hf | hres
          · exact .inl hf
          · exact .inr (.arb hP hvis hn hc' rfl hres)
        · by_cases hfold : ∃ T m hdr τs vs ηs ζ φ, n = .adt T m false hdr τs vs ηs ζ φ
          · obtain ⟨T, m, hdr, τs, vs, ηs, ζ, φ, rfl⟩ := hfold
            cases e with
            | field k =>
                simp only [Value.childAt] at hc'
                have hHFr : ∀ z ∈ Ω.hidden, z ∉ root.toBC.lifetimes := fun z hz hl => by
                  have h0 := hhw.2.2.1 x root hm
                  have hzm : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
                    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hl⟩
                  rw [h0] at hzm
                  exact absurd hzm (Finset.notMem_empty z)
                rcases Env.form_fold_at hwf hhw hle hm
                    (hE _ _ (DeadFormsImage.mem_toBC_of_named_cur hb hcur)) hHFr hvis hn hc' hr' with
                  hf | hres
                · exact .inl hf
                · exact .inr (.fold hP hvis hn rfl hc' hres)
            | var => simp [Value.childAt] at hc'
            | deref => simp [Value.childAt] at hc'
            | loan => simp [Value.childAt] at hc'
            | cycle => simp [Value.childAt] at hc'
            | bot => simp [Value.childAt] at hc'
            | ifThenElse => simp [Value.childAt] at hc'
          · by_cases harl : ∃ a τ_p₁ τ_c₁ β τ_f, n = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c'
            · obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, rfl⟩ := harl
              have hHFr : ∀ z ∈ Ω.hidden, z ∉ root.toBC.lifetimes := fun z hz hl => by
                have h0 := hhw.2.2.1 x root hm
                have hzm : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
                  Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hl⟩
                rw [h0] at hzm
                exact absurd hzm (Finset.notMem_empty z)
              cases e with
              | loan =>
                  by_cases hsh : ∃ γ v P', c' = .fakeMutLoan γ v ∧ Pb = .loan :: P' ∧
                      v.StructAlong P'
                  · rcases Env.form_arl_at hwf hhw hle hm
                        (hE _ _ (DeadFormsImage.mem_toBC_of_named_cur hb hcur)) hHFr hvis hn hr' with
                      hf | hres | hres
                    · exact .inl hf
                    · exact absurd hsh hres
                    · exact .inr (.arl hP hvis hn rfl hres)
                  · /- R-IMG-PATH (round 25): the content is tied to `⌊β mut τ_f⌋` (the WF clause),
                       endable by Endable-ReservedLoan; the composed mirror from there. -/
                    have hen := DeadFormsImage.endable_of_visible Pa root
                      (hE _ _ (DeadFormsImage.mem_toBC_of_named_cur hb hcur)) hvis hn
                    have hsubN := Read.toBC_lifetimes_subset hn hvis
                    obtain ⟨-, hwBC, -, htie⟩ := (hwf.bindingsWf _ hm).read_at hn hD
                    simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hen hsubN hwBC htie
                    obtain ⟨-, hτfend, -⟩ := BC.Ty.Endable_resLoan.mp hen
                    obtain ⟨-, -, -, -, hτfw, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwBC
                    rcases form_chain hwf hhw hle hall hb hnv Pb (Pc := Pa ++ [.loan]) (by simp [hP])
                        (Read.append hn (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩))
                        htie (.endable (BC.Ty.Endable_mutLoan.mpr hτfend)
                          (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfw, hβc⟩)
                          (fun z hz hl => hHFr z hz
                            (hsubN (BC.SubtypeInvNodes.lifetimes_resLoan_future hl))))
                        ((Value.AnchorsHidden.read_visible (hhw.2.2.2 _ root hm) hvis hn).childAt_e2
                          hc' (by simp)) hr' with hf | hres
                    · exact .inl hf
                    · exact .inr (.arlChain hP hvis hn rfl hsh hres)
              | var => simp [Value.childAt] at hc'
              | deref => simp [Value.childAt] at hc'
              | field _ => simp [Value.childAt] at hc'
              | cycle => simp [Value.childAt] at hc'
              | bot => simp [Value.childAt] at hc'
              | ifThenElse => simp [Value.childAt] at hc'
            · /- No other node is entered by a non-visible step: the remaining path nodes
                 (`pathNode_cases`) are entered visibly, and a type-variable payload is excluded
                 by `hnv` (the former residue `stop`). -/
              exfalso
              have hev : e ≠ .var := hnv e (by
                rw [hP]
                exact List.mem_append_right _ List.mem_cons_self)
              rcases pathNode_cases hc' (fun h => hns (structAlong_visible_e2 h)) hps hfs hev with
                ⟨γ, rfl, rfl⟩ | ⟨vis, ℓ', α, rfl, rfl⟩ |
                ⟨ℓ', α₀', α, τ_p₁, vis, β₀, β', τ_f, τs, rfl, rfl⟩ | ⟨s, bb, τ_i_0, τ, rfl, rfl⟩ |
                ⟨a, τ_p₁, τ_c₁, β', τ_f, rfl, -⟩ | ⟨α, τ'_p, β', τ_f, rfl, -⟩ |
                ⟨T, m, hdr, τs, vs, ηs, ζ, φ, k, rfl, -, -⟩
              · exact hns (Value.visibleAlong_nil c')
              · exact hns (Value.visibleAlong_nil c')
              · exact hns (Value.visibleAlong_nil c')
              · exact hns (Value.visibleAlong_nil c')
              · exact harl ⟨a, τ_p₁, τ_c₁, β', τ_f, rfl⟩
              · exact harb ⟨α, τ'_p, β', τ_f, rfl⟩
              · exact hfold ⟨T, m, hdr, τs, vs, ηs, ζ, φ, rfl⟩

end BorrowCheck.LLBCA.PinnedFormSteps

/-! ## `dead_forms` is state-local (R27.27 §1b; from `E2StateLocal.lean`)

`reports/bc3-hcs-design-v17.md` R27.27 §1b and §3. Proof-only; stated over existing definitions
(`Env.DeadForms`, `Sim/Environment/DeadForms.lean`). No rule, invariant or theorem statement is
changed.

E2's premise is BC-endability of the post-state, so every producer gets `dead_forms` from one lemma
at its post-state, `Env.DeadForms.of_stateLocal`, instead of carrying it:
* the subject's path is visible: BC's `endable` reaches its exact image (`form_of_endable_visible`),
  lifted to the hidden extension by the `lifetimes_nl` form of the `hCP` lift (`Env.hCP_lift_nl`,
  from `BC.subtype_leExcept_lifetimes`; R-IMG-HID is closed: `hidden_wf` makes the BC view of a named
  binding free of hidden lifetimes outside the layout annotations, which is all the lift needs);
* otherwise its first non-visible step (`Read.visible_or_firstBlocker`) enters
  - a `⊥(some …)`, VML, `RL(false)` or CRL content: the WF `Forgettable` (`Env.wfForgettableDeadForm`);
  - a PMB/CMB content at a structural position: the mirror (`DeadFormsImage.form_of_mirror`) with
    the `lifetimes_nl` transfer `DeadFormsImage.MirrorTransfer.hctx_nl`;
  - a type-variable payload: excluded by `var_frozen`;
  - the remaining cases are the named residues `Env.WideImageResidueAt` (R-IMG-NEST, R-IMG-PATH,
    R-IMG-HDR).
* A named current-frame subject that is not visible goes through the composed mirrors of
  `PinnedFormSteps.form_nestedG` instead, whose residue `PinnedFormSteps.NestResidueG` is narrower;
  the wide residue is kept for the held values only. Both are discharged by the one open obligation
  `Env.imageResidue_TODO` (over `Env.ImageResidueAt`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A read path is visible, or it has a first non-visible step: `P = P₁ ++ e :: P₂` with `P₁`
    visible, `u` read at `P₁`, `c = u.e`, and `e` not a visible step of `u`. -/
theorem Read.visible_or_firstBlocker :
    ∀ {P : PathElems} {root t : Value}, Read root P t →
      root.VisibleAlong P ∨ ∃ P₁ e P₂ u c, P = P₁ ++ e :: P₂ ∧ root.VisibleAlong P₁ ∧
        Read root P₁ u ∧ u.childAt e = some c ∧ u.visibleChildAt e = none ∧ Read c P₂ t
  | [], root, _, _ => .inl (Value.visibleAlong_nil root)
  | e :: P, root, t, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases hv : root.visibleChildAt e with
      | none =>
          exact .inr ⟨[], e, P, root, c, rfl, Value.visibleAlong_nil root, .base rfl rfl, hc, hv,
            hrc⟩
      | some c' =>
          have hc' := Value.childAt_of_visibleChildAt hv
          rw [hc] at hc'
          obtain rfl := Option.some.inj hc'
          rcases Read.visible_or_firstBlocker hrc with hvis |
              ⟨P₁, e', P₂, u, c₂, hP, hvis₁, hu, hc₂, hn, hr₂⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c, hv, hvis⟩)
          · exact .inr ⟨e :: P₁, e', P₂, u, c₂, by rw [hP, List.cons_append],
              Value.visibleAlong_cons.mpr ⟨c, hv, hvis₁⟩, Read.cons_iff.mpr ⟨c, hc, hu⟩, hc₂, hn,
              hr₂⟩

/-- **R-IMG-NEST blockers** (R27.25 §1, generalised): the first non-visible step of a subject's path
    enters a folded value, an activated reserved loan or an activated reserved borrow. The image of
    the subject has to be composed through that container's mirror (the fold mirror
    `DeadFormsImage.form_of_fold_mirror`, the ARB mirror `DeadFormsImage.form_of_arb_mirror`, the
    ARL content), with the transfer to the hidden extension of their header obligations. -/
def Value.ImgNestBlocker (u : Value) : Prop :=
  (∃ T n hdr τs vs ηs ζ φ, u = .adt T n false hdr τs vs ηs ζ φ) ∨
    (∃ α τ_p τ_c β τ_f v, u = .activatedResLoan α τ_p τ_c β τ_f v) ∨
    (∃ α τ_p β τ_f v, u = .activatedResBorrow α τ_p β τ_f v)

/-- The shapes of a first non-visible step `u.e = c`. -/
theorem Value.firstBlocker_cases {u c : Value} {e : PathElem} (hc : u.childAt e = some c)
    (hn : u.visibleChildAt e = none) :
    (∃ x, u = .var x c ∧ e = .var) ∨
      (∃ τ, u = .bot (some c) τ) ∨
      (∃ ℓ α₀ β τ_p_0 τ_p τ_c, u = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c) ∨
      (∃ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c, u = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∨
      (∃ α₀ α τ_f τs, u = .virtualMutLoan α₀ α c τ_f τs) ∨
      (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) ∨
      (∃ α τ₀ τ, u = .deadShrBorrow α τ₀ τ (some c)) ∨
      u.ImgNestBlocker := by
  cases u with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      exact nomatch hc.symm.trans (Value.childAt_of_isLeaf rfl e)
  | deadMutBorrow α a b c d o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))))))
          | _ => simp [Value.childAt] at hc
  | deadShrBorrow α a b o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))))
          | _ => simp [Value.childAt] at hc
  | var x v =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl ⟨x, rfl, rfl⟩
      | _ => simp [Value.childAt] at hc
  | box v =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.childAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.childAt] at hc
  | fakeMutLoan α v =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.childAt] at hc
  | shrLoan vis ℓ α v =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.childAt] at hc
  | ifThenElse s τ v v₁ v₂ =>
      cases e with
      | ifThenElse => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.visibleChildAt, hc] at hn
          cases hn
      | _ => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inl ⟨ℓ, α₀, β, τ_p_0, τ_p, τ_c, rfl⟩))
      | _ => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr (.inl ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩)))
      | _ => simp [Value.childAt] at hc
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inl ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, rfl⟩))))
      | _ => simp [Value.childAt] at hc
  | virtualMutLoan α₀ α v τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨α₀, α, τ_f, τs, rfl⟩)))))
      | _ => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases e with
      | loan =>
          cases res with
          | true => simp [Value.visibleChildAt] at hn
          | false =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
                ⟨ℓ, α₀, α, τ_p, vis, β₀, β, τ_f, τs, rfl⟩))))))
      | _ => simp [Value.childAt] at hc
  | activatedResLoan α τ_p τ_c β τ_f v =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inl ⟨α, τ_p, τ_c, β, τ_f, v, rfl⟩))))))))))
  | activatedResBorrow α τ_p β τ_f v =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr ⟨α, τ_p, β, τ_f, v, rfl⟩))))))))))
  | adt T n cons hdr τs vs ηs ζ φ =>
      cases cons with
      | false =>
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            (.inl ⟨T, n, hdr, τs, vs, ηs, ζ, φ, rfl⟩)))))))))
      | true =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              simp only [Value.visibleChildAt, hc] at hn
              cases hn
          | _ => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none => exact (Value.childAt_botNone hc).elim
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inl ⟨τ, rfl⟩)
          | _ => simp [Value.childAt] at hc

/-- **The wide residues of the image lemma** at a position `π` of `Ω` (R27.25 §1, R27.27 §1b): the
    first non-visible step of `π` (`π.projs = P₁ ++ e :: P₂`, `P₁` visible in the binding's value
    `root`, `u` read at `P₁`, `c = u.e`) enters
    * an activated reserved loan:
      - its content is a fake mutable loan entered along a structural path, and the content's mirror
        (`Env.form_arl_at`) leaves its R-IMG-HDR or R-IMG-ARLH row (round 19);
      - otherwise the content is tied to `⌊β mut τ_f⌋`, and the composed mirror
        (`PinnedFormSteps.form_chain`) leaves a `PinnedFormSteps.ChainResidue` (round 25);
    * a folded value, the fold mirror at the field (`Env.form_fold_at`) leaving
      `Env.FoldImageResidue` (round 18);
    * an activated reserved borrow, whose content `c` is tied to `&β mut (τ_f | τ'_p)`, and the
      composed mirror leaves a `ChainResidue` of `c` against it (round 25; round 18: the structural
      mirror only);
    * the content `c` of a PMB/CMB with stored type `τ_c`, and the composed mirror leaves a
      `ChainResidue` of `c` against `τ_c` (round 25).
    R-IMG-HID is not a residue any more (`DeadFormsImage.MirrorTransfer.hctx_nl`). Narrowed for the
    named current-frame subjects by `Env.ImageResidueAt`. -/
def Env.WideImageResidueAt (D : BC.DeclCtx) (Δb : BC.TyVarCtx) (K : LftCtx) (Ω : Env) (π : Path) : Prop :=
  ∃ (b : Binder) (root : Value) (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u c : Value),
    Ω.bindings[π.pos]? = some (b, root) ∧ π.projs = P₁ ++ e :: P₂ ∧ root.VisibleAlong P₁ ∧
    Read root P₁ u ∧ u.childAt e = some c ∧
    ((∃ α τ_p τ_c β τ_f, u = .activatedResLoan α τ_p τ_c β τ_f c ∧
        ((∃ γ v P', c = .fakeMutLoan γ v ∧ P₂ = .loan :: P' ∧ v.StructAlong P' ∧
            (DeadFormsImage.MirrorResidue τ_f (PathElems.toBCS P') ∨
              DeadFormsImage.LoanHeaded τ_f)) ∨
          ((¬ ∃ γ v P', c = .fakeMutLoan γ v ∧ P₂ = .loan :: P' ∧ v.StructAlong P') ∧
            PinnedFormSteps.ChainResidue D Δb K false c (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₂))) ∨
      (∃ T m hdr τs vs ηs ζ φ k, u = .adt T m false hdr τs vs ηs ζ φ ∧ e = .field k ∧
        Env.FoldImageResidue D T m hdr τs ηs k c P₂) ∨
      (∃ τ_c, PinnedFormSteps.PinnedStored u c τ_c ∧ PinnedFormSteps.ChainResidue D Δb K false c τ_c P₂) ∨
      ∃ α τ'_p β τ_f, u = .activatedResBorrow α τ'_p β τ_f c ∧
        PinnedFormSteps.ChainResidue D Δb K false c (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_p) P₂)

/-- **The narrowed residues of the image lemma** for a subject of `dead_forms` at `π` (round 9):
    * a held value (`π.pos < H.length`): the wide residue `Env.WideImageResidueAt` (the held values
      are anonymous, so `PinnedFormSteps.form_nestedG`, stated for named current-frame bindings, does
      not apply there; its composed mirror `PinnedFormSteps.form_chain` does, from the first
      blocker);
    * a named current-frame binding `root`: a `PinnedFormSteps.NestResidueG` of `root` along
      `π.projs`, at valid lifetimes (`NestResidueG … false`; in the `ChainResidue`s: `pathHdr`
      (R-IMG-HDR above a path node); R-IMG-NEST header `pinHdr`; the fold rows `fold`,
      `foldVia`). -/
def Env.ImageResidueAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' : LftCtx) (held : List Value) (Ω : Env) (π : Path) : Prop :=
  (π.pos < held.length ∧ (Env.consAnonList held Ω).WideImageResidueAt D Δ.toBC (Env.hctx Γ' (Env.consAnonList held Ω)) π) ∨
    ∃ (x : String) (root : Value),
      (Env.consAnonList held Ω).bindings[π.pos]? = some (BC.Binder.named x, root) ∧
      ¬ (Env.consAnonList held Ω).OutsideCurFrame π ∧
      PinnedFormSteps.NestResidueG D Δ.toBC (Env.hctx Γ' (Env.consAnonList held Ω)) false
        (Env.consAnonList held Ω) root π.projs

/-- **The visible case of the state-local form**: in a state `E` well formed in `Γ` with
    `hidden_wf`, a dead plain mutable borrow at a visible position of a binding whose value has its
    BC view endable in a weakening `Γ'` and naming no hidden lifetime outside its layout annotations
    has its form in `Γ'^E`: BC's `endable` reaches its exact image, lifted by `Env.hCP_lift_nl`. -/
theorem Env.form_stateLocal_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {E : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ E ad) (hhw : Env.HiddenWf Γ E)
    (hle : BC.Ctx.Le Γ Γ') {π : Path} {b : Binder} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : E.bindings[π.pos]? = some (b, root)) (hE : BC.Ty.Endable D Δ.toBC Γ' root.toBC)
    (hHF : ∀ z ∈ E.hidden, z ∉ root.toBC.lifetimes)
    (hrd : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hvis : root.VisibleAlong π.projs) :
    HasType D Δ (Env.hctx Γ' E) ∅ w τ_p := by
  have hm := List.mem_of_getElem? hb
  have hD := hwf.declsWf
  have hX : ∀ z ∈ E.hidden, z ∉ Γ'.live := fun z hz hl =>
    hhw.not_live z hz (BC.Ctx.Le.mem_live_of_live hle hl)
  have hs := DeadFormsImage.form_of_endable_visible _ root hE hvis hrd
  obtain ⟨-, -, -, hwv, hτp⟩ := (hwf.bindingsWf _ hm).read_at hrd hD
  have hsubL := Read.toBC_lifetimes_subset hrd hvis
  refine Env.hCP_lift_nl hD hX hwv.toBC hwv.toBC_closed hτp.toL (hτp.closed _)
    (fun z hz hl => hHF z hz (hsubL ?_)) (fun z hz hl => hHF z hz (hsubL ?_))
    (fun z _ => BC.LftSet.lifetimes_empty (Z := {z}) z (Finset.mem_singleton_self z)) hs
  · simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
    exact .inr hl
  · simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
    exact .inl (.inr hl)

/-- **The state-local form, or a named residue.** In a state `E` well formed in `Γ` with
    `hidden_wf` and `var_frozen`, let `Γ'` weaken `Γ`, and let a dead plain mutable borrow be read
    at `π` in a binding whose value `root` has its BC view endable in `Γ'` and naming no hidden
    lifetime outside its layout annotations. Then the borrow has its form in `Γ'^E`, or `π` falls
    into a wide residue of the image lemma (`Env.WideImageResidueAt`). -/
theorem Env.form_stateLocal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ_v : LftCtx} {E : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ E ad) (hhw : Env.HiddenWf Γ E)
    (hvf : Env.VarPayloadsFrozen Γ_v E) (hall : Env.AllValidLifetimes Γ E) (hle : BC.Ctx.Le Γ Γ')
    {π : Path} {b : Binder}
    {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : E.bindings[π.pos]? = some (b, root)) (hE : BC.Ty.Endable D Δ.toBC Γ' root.toBC)
    (hHF : ∀ z ∈ E.hidden, z ∉ root.toBC.lifetimes)
    (hr : EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' E) ∅ w τ_p ∨ E.WideImageResidueAt D Δ.toBC (Env.hctx Γ' E) π := by
  obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hm := List.mem_of_getElem? hb
  have hD := hwf.declsWf
  rcases Read.visible_or_firstBlocker hrd with hvis | ⟨P₁, e, P₂, u, c, hπ, hvis₁, hu, hc, hn, hrc⟩
  · exact .inl (Env.form_stateLocal_visible hwf hhw hle hb hE hHF hrd hvis)
  have hu' : EnvRead E ⟨π.pos, P₁⟩ u := EnvRead.iff_bindings.mpr ⟨_, root, hb, hu⟩
  have hnv : ∀ e' ∈ π.projs, e' ≠ .var := hvf.deadMB_varFree hm hrd
  have hancU : u.AnchorsHidden := (hhw.2.2.2 _ root hm).read_visible hvis₁ hu
  /- The composed mirror (R-IMG-PATH, round 25): the content `c` tied to an endable, well-formed,
     hidden-free type `T`. -/
  have hchain : ∀ (T : BC.Ty) (Α' : BC.LftSet), HasType D Δ (Env.hctx Γ E) Α' c T →
      T.Endable D Δ.toBC Γ' → BC.Ty.WellFormed D Δ.toBC T →
      (∀ z ∈ E.hidden, z ∉ T.lifetimes) → c.AnchorsHidden →
      HasType D Δ (Env.hctx Γ' E) ∅ w τ_p ∨ PinnedFormSteps.ChainResidue D Δ.toBC (Env.hctx Γ' E) false c T P₂ :=
    fun T Α' htie hend hTw hTHF hanc =>
      PinnedFormSteps.form_chain hwf hhw hle (fun _ => hall) hb hnv P₂ (Pc := P₁ ++ [e])
        (by simp [hπ]) (Read.append hu (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩))
        htie (.endable hend hTw hTHF) hanc hrc
  /- The PMB/CMB mirror: the content `c` is tied to the stored type `τ_c` (`htie`), which is
     endable in `Γ'` and names no hidden lifetime outside its layout annotations. -/
  have hmirror : ∀ (τ_c : BC.Ty), PinnedFormSteps.PinnedStored u c τ_c →
      HasType D Δ (Env.hctx Γ E) ∅ c τ_c → BC.Ty.WellFormed D Δ.toBC τ_c →
      τ_c.Endable D Δ.toBC Γ' → (∀ z ∈ E.hidden, z ∉ τ_c.lifetimes) →
      HasType D Δ (Env.hctx Γ' E) ∅ w τ_p ∨ E.WideImageResidueAt D Δ.toBC (Env.hctx Γ' E) π := by
    intro τ_c hst htie hτcw hτend hτHF
    rcases hchain τ_c ∅ htie hτend hτcw hτHF (hancU.childAt_e2 hc
        (PinnedFormSteps.childAt_ne_bot hc (PinnedFormSteps.pinnedStored_not_forget hst))) with
      h | h
    · exact .inl h
    · exact .inr ⟨b, root, P₁, e, P₂, u, c, hb, hπ, hvis₁, hu, hc, .inr (.inr (.inl ⟨τ_c, hst, h⟩))⟩
  have hsubU : u.toBC.lifetimes ⊆ root.toBC.lifetimes := Read.toBC_lifetimes_subset hu hvis₁
  have hendU := DeadFormsImage.endable_of_visible P₁ root hE hvis₁ hu
  have hwu := (hwf.bindingsWf _ hm).read_at hu hD
  rcases Value.firstBlocker_cases hc hn with ⟨x, rfl, rfl⟩ | ⟨τ, rfl⟩ |
      ⟨ℓ', α₀', β, τ'_p_0, τ'_p, τ_c, rfl⟩ | ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, τ_c, rfl⟩ |
      ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨α₀', α', τ_f, τs, rfl⟩ |
      ⟨ℓ', α₀', α', τ'_p, vis, β₀, β, τ_f, τs, rfl⟩ | ⟨αd, a₁, b₁, c₁, d₁, rfl⟩ |
      ⟨αd, a₁, b₁, rfl⟩ | hnest
  · -- a type-variable payload: excluded by `var_frozen`
    rw [hπ] at hnv
    exact absurd rfl (hnv .var (List.mem_append_right _ (List.mem_cons_self ..)))
  · exact .inl (HasType.hctx_of_le hhw hle
      (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu' (.inl ⟨c, τ, rfl⟩) hr))
  · obtain ⟨-, -, htie, -, -, hτcw, -⟩ := hwu
    simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hendU hsubU
    exact hmirror τ_c (.inl ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩) htie hτcw
      (BC.Ty.Endable_mutBorrow.mp hendU).2
      (fun z hz hl => hHF z hz (hsubU (by
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hl)))
  · obtain ⟨-, -, htie, -, -, hτcw, -⟩ := hwu
    simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hendU hsubU
    exact hmirror τ_c (.inr ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, rfl⟩) htie hτcw
      (BC.Ty.Endable_mutBorrow.mp hendU).2
      (fun z hz hl => hHF z hz (hsubU (by
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hl)))
  · exact .inl (HasType.hctx_of_le hhw hle (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inl ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, c, rfl⟩)))) hr))
  · exact .inl (HasType.hctx_of_le hhw hle (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inl ⟨α₀', α', c, τ_f, τs, rfl⟩)) hr))
  · exact .inl (HasType.hctx_of_le hhw hle (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inl ⟨ℓ', α₀', α', τ'_p, c, vis, β₀, β, τ_f, τs, rfl⟩))) hr))
  · exact .inl (HasType.hctx_of_le hhw hle (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inl ⟨αd, a₁, b₁, c₁, d₁, c, rfl⟩))))) hr))
  · exact .inl (HasType.hctx_of_le hhw hle (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inr ⟨αd, a₁, b₁, c, rfl⟩))))) hr))
  · by_cases harb : ∃ α τ'_q β τ_f, u = .activatedResBorrow α τ'_q β τ_f c
    · /- An activated reserved borrow: its content is tied to the mirror `&β mut (τ_f | τ'_q)`,
         endable by Endable-ReservedBorrow (`τ'_q` and the dead clause). -/
      obtain ⟨α, τ'_q, β, τ_f, rfl⟩ := harb
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hendU hsubU
      obtain ⟨hpq, hdq⟩ := BC.Ty.Endable_resBorrow.mp hendU
      obtain ⟨hwBC, -, htie⟩ := hwu
      simp only [BC.LftVar.monadLift_eq_ofOpt] at hwBC htie
      obtain ⟨hcp, hqw, hfw, -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwBC
      have hTw : (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_q).WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp.symm, hfw, hqw, hβc⟩
      have hτHF : ∀ z ∈ E.hidden,
          z ∉ (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ'_q).lifetimes := fun z hz hl =>
        hHF z hz (hsubU (by
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hl ⊢
          rcases hl with (hl | hl) | hl
          · exact .inl (.inr hl)
          · exact .inr hl
          · exact .inl (.inl (.inr hl))))
      rcases hchain _ _ htie (BC.Ty.Endable_mutBorrow.mpr ⟨hdq, hpq⟩) hTw hτHF
          (hancU.childAt_e2 hc (by
            cases e with
            | loan => simp
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)) with
        h | h
      · exact .inl h
      · exact .inr ⟨b, root, P₁, e, P₂, _, c, hb, hπ, hvis₁, hu, hc,
          .inr (.inr (.inr ⟨α, τ'_q, β, τ_f, rfl, h⟩))⟩
    · rcases hnest with ⟨T, m, hdr, τs, vs, ηs, ζ, φ, rfl⟩ | ⟨α, τ_q, τ_c, β, τ_f, c₀, rfl⟩ |
          ⟨α, τ'_q, β, τ_f, c₀, rfl⟩
      · cases e with
        | field k =>
            simp only [Value.childAt] at hc
            rcases Env.form_fold_at hwf hhw hle hm hE hHF hvis₁ hu hc hrc with hf | hres'
            · exact .inl hf
            · exact .inr ⟨b, root, P₁, .field k, P₂, _, c, hb, hπ, hvis₁, hu, hc,
                .inr (.inl ⟨T, m, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hres'⟩)⟩
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc
      · cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            by_cases hsh : ∃ γ v P', c₀ = .fakeMutLoan γ v ∧ P₂ = .loan :: P' ∧ v.StructAlong P'
            · rcases Env.form_arl_at hwf hhw hle hm hE hHF hvis₁ hu hrc with hf | hres' | hres'
              · exact .inl hf
              · exact absurd hsh hres'
              · exact .inr ⟨b, root, P₁, .loan, P₂, _, _, hb, hπ, hvis₁, hu, rfl,
                  .inl ⟨α, τ_q, τ_c, β, τ_f, rfl, .inl hres'⟩⟩
            · /- R-IMG-PATH (round 25): the content is tied to `⌊β mut τ_f⌋` (the WF clause),
                 endable by Endable-ReservedLoan; the composed mirror from there. -/
              obtain ⟨-, hwBC, -, htie⟩ := hwu
              simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hendU hsubU hwBC htie
              obtain ⟨-, hτfend, -⟩ := BC.Ty.Endable_resLoan.mp hendU
              obtain ⟨-, -, -, -, hτfw, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwBC
              rcases hchain _ _ htie (BC.Ty.Endable_mutLoan.mpr hτfend)
                  (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfw, hβc⟩)
                  (fun z hz hl => hHF z hz (hsubU (BC.SubtypeInvNodes.lifetimes_resLoan_future hl)))
                  (hancU.childAt_e2 (e := .loan) rfl (by simp)) with h | h
              · exact .inl h
              · exact .inr ⟨b, root, P₁, .loan, P₂, _, _, hb, hπ, hvis₁, hu, rfl,
                  .inl ⟨α, τ_q, τ_c, β, τ_f, rfl, .inr ⟨hsh, h⟩⟩⟩
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | field _ => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc
      · cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact absurd ⟨α, τ'_q, β, τ_f, rfl⟩ harb
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | field _ => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc

/-- **`Env.imageResidue_TODO`** (R27.27 §1b): the image-lemma gaps, as one obligation. A subject of
    `dead_forms` at a position falling into a narrowed residue (`Env.ImageResidueAt`) has its form
    in every weakening `Γ'` of `Γ` making the named bindings and the held values endable, in a state
    with `hidden_wf`, `var_frozen` and held values naming no hidden lifetime outside their layout
    annotations (`hheld`; the premises of its only caller, `Env.DeadForms.of_stateLocal`).
    TODO(selfref): open rows
    * named current-frame subjects, `PinnedFormSteps.NestResidueG` at `ko = false` (through the
      composed mirrors of `PinnedFormSteps.form_nestedG`, with `Env.AllValidLifetimes`; R-IMG-NEST
      `stop` is closed, round 25), and held values, `Env.WideImageResidueAt` (through the same
      composed mirror `PinnedFormSteps.form_chain` from the first blocker). Both end in:
      - `Env.FoldImageResidue` at a first-blocker fold (below);
      - the R-IMG-HDR and R-IMG-ARLH rows of `Env.ArlImageResidue` at a first-blocker activated
        reserved loan whose content is a fake mutable loan entered along a structural path (below;
        any other content goes through the composed mirror, `arlChain`);
      - `PinnedFormSteps.ChainResidue … false` rows of a PMB/CMB, activated reserved borrow or
        activated reserved loan content (the recursive `step` and `nest` rows compose; the leaves
        are):
        + R-IMG-HDR above a path node: `pathHdr` (the stored type leaves the structural heads at
          a non-`⊥` node strictly above a path node `n`). The generic peel (`structPath_peelG`
          with `FieldGood.peelGoodIn`, round 30) peels the `…-Right` rules, gives the kill-step at
          a forgettable node, and follows Subtype-Cons-Adt ties to non-pending ADT types into
          their field types (declared ADT nodes included, `FieldGood.declAdt_field`); `n` tied to
          a `FieldGood` type composes (`nodeInvG`, round 33). Only `ko = true` is left: row (a),
          a node above `n` forgettable only in `Γ'^Ω`, is closed (rounds 32, 34:
          `bcForgettable_descend_e2` carries the BC forgettability to the subject through
          visible children, PMB/CMB and activated contents and fold fields, Forgettable-Adt
          holding at every existential instantiation), and row (b), `n` tied to a declared node,
          is closed (round 33: `form_chain` recurses over `FieldGood` targets, leaving only
          `foldDecl` below). (`hdr`, R-IMG-HDR at a structural path, is closed, round 30:
          `form_chain` runs the generic peel in `Γ'^Ω`, where a pending ADT type is
          forgettable.)
        + R-IMG-NEST header: `pinHdr` (a nested PMB/CMB at a position where the enclosing stored
          type reads no mutable-borrow type);
        + R-IMG-PATH in a fold's field: `fold` (a reflexively tied fold: `Env.FoldImageResidue`)
          and `foldVia` (round 26: a fold tied by Subtype-Adt or -AdtStructAdt, the mirror through
          the related ADT type leaving `Env.FoldViaResidue`, the same two rows), and `foldDecl`
          (rounds 33, 34: a fold tied to a declared non-variable node of a field type, `DeclNode`,
          left only when its constructor has existentials).
      (R-IMG-PATH `kill`, `rlLeft` and the `⊥` headers are closed at `ko = false`, round 26:
      `Env.form_of_bcForgettable`, whose anchor premise `anchors_dead` follows from `hidden_wf`'s
      `anchors_hidden`; a Subtype-AdtStruct fold tie is composed, `fold_adtStruct_tie`.)
    * `Env.FoldImageResidue` / `Env.FoldViaResidue`: the subject's path in the field is not
      structural (R-IMG-PATH in a fold's field: the instantiated field type names the hidden
      existentials and is not endable on its own, Endable-Adt checking only the dead headers it
      reaches structurally, so the composed mirror does not apply), or the instantiated field type
      leaves the structural heads (R-IMG-HDR) (R-IMG-2ST is closed, round 23: `adt_twoState_ex`);
    * `Env.ArlImageResidue`, second disjunct (round 19, `reports/bc3-w3-r19.md`): the future type
      leaves the structural heads (R-IMG-HDR), or the content is re-checked by
      Subtype-MutableLoan-Right against a loan- or reserved-borrow-headed future type (R-IMG-ARLH,
      UNKNOWN). The congruence, Dead-Left and Subtype-Bot outcomes are the mirror, and RightForget's
      `Forgettable` premise is the full form (`DeadFormsImage.form_of_arlContent`). (Its first
      disjunct, a content that is no fake mutable loan entered structurally, is no residue any more:
      round 25, `arlChain`.)
    Verdict UNKNOWN (TRUE expected: R27.25 §1 argues each row from the WF ties of the enclosing
    containers; `var_frozen` excludes the type-variable payloads from R-IMG-PATH, `hheld` gives the
    held values the hidden-freeness that `hidden_wf`'s clause 3 gives the named bindings). It is the
    only open part of the derived `dead_forms` (`Env.SimInvariant.deadForms`). R-IMG-HID is closed
    (`DeadFormsImage.MirrorTransfer.hctx_nl`). -/
theorem Env.imageResidue_TODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ_v : LftCtx}
    {held : List Value} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ (Env.consAnonList held Ω) ad)
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (hvf : Env.VarPayloadsFrozen Γ_v (Env.consAnonList held Ω))
    (hheld : ∀ v ∈ held, ∀ z ∈ (Env.consAnonList held Ω).hidden, z ∉ v.toBC.lifetimes)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hnh : Env.NamedOrHeldAt held Ω π)
    (hnifhc : ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀)
    (hle : BC.Ctx.Le Γ Γ') (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC)
    (hH : ∀ v ∈ held, BC.Ty.Endable D Δ.toBC Γ' v.toBC)
    (hres : Env.ImageResidueAt D Δ Γ' held Ω π) :
    HasType D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) ∅ w τ_p := by
  sorry

/-- A held position of `Ω_H` reads the held value. -/
theorem Env.consAnonList_getElem?_lt_e2 {held : List Value} {Ω : Env} {i : Nat}
    (hi : i < held.length) :
    (Env.consAnonList held Ω).bindings[i]? = some (BC.Binder.anon, held[i]) := by
  rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hi),
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- **`Env.DeadForms.of_stateLocal`** (R27.27 §1b): `dead_forms` holds at any state well formed in
    `Γ` with `hidden_wf` and `var_frozen` whose held values name no hidden lifetime outside their
    layout annotations. E2's premise (endability of the named bindings and the held values in the
    weakening `Γ'`) gives the form at every visible position (`Env.form_stateLocal_visible`); at a
    held value, at every first blocker other than the wide residues (`Env.form_stateLocal`); at a
    named current-frame binding, through the composed mirrors (`PinnedFormSteps.form_nestedG`). The
    narrowed residues (`Env.ImageResidueAt`) are `Env.imageResidue_TODO`.
    `hheld` is the held twin of `hidden_wf`'s third conjunct (stated there for the named bindings);
    it is a premise of the producers with held values (TRUE expected: the held values are read from
    named bindings of the current frame, or built from literals and operands). -/
theorem Env.DeadForms.of_stateLocal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_v : LftCtx}
    {held : List Value} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ (Env.consAnonList held Ω) ad)
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (hvf : Env.VarPayloadsFrozen Γ_v (Env.consAnonList held Ω))
    (hall : Env.AllValidLifetimes Γ (Env.consAnonList held Ω))
    (hheld : ∀ v ∈ held, ∀ z ∈ (Env.consAnonList held Ω).hidden, z ∉ v.toBC.lifetimes) :
    Env.DeadForms D Δ Γ held Ω := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hnh hnifhc Γ' hle hE hH
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  rcases hnh with hlt | ⟨hcur, x, u, hbn⟩
  · -- a held value: the state-local form, or the wide residue
    rw [Env.consAnonList_getElem?_lt_e2 hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Env.form_stateLocal hwf hhw hvf hall hle (Env.consAnonList_getElem?_lt_e2 hlt)
        (hH _ (List.getElem_mem hlt)) (hheld _ (List.getElem_mem hlt)) hr with h | hres
    · exact h
    · exact Env.imageResidue_TODO hwf hhw hvf hheld hr (.inl hlt) hnifhc hle hE hH
        (.inl ⟨hlt, hres⟩)
  · -- a named current-frame binding: visible, or the composed mirrors (`NestResidueG`)
    rw [hbn] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hm := List.mem_of_getElem? hbn
    have hEu : BC.Ty.Endable D Δ.toBC Γ' u.toBC :=
      hE x u.toBC (by
        simpa only [Env.toBC_consAnonList] using DeadFormsImage.mem_toBC_of_named_cur hbn hcur)
    by_cases hvis : u.VisibleAlong π_b.projs
    · refine Env.form_stateLocal_visible hwf hhw hle hbn hEu (fun z hz hl => ?_) hrd hvis
      have h0 := hhw.2.2.1 x u hm
      have hzm : z ∈ (Env.consAnonList held Ω).hidden.toFinset ∩ u.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hl⟩
      rw [h0] at hzm
      exact absurd hzm (Finset.notMem_empty z)
    · have hE' : BC.Env.Endable D Δ.toBC Γ' (Env.consAnonList held Ω).toBC := by
        simpa only [Env.toBC_consAnonList] using hE
      rcases PinnedFormSteps.form_nestedG hwf hhw hle (ko := false) (fun _ => hall) hE' hbn hcur
          (hvf.deadMB_varFree hm hrd) hrd hvis with h | hnr
      · exact h
      · exact Env.imageResidue_TODO hwf hhw hvf hheld hr (.inr ⟨hcur, x, u, hbn⟩) hnifhc hle hE hH
          (.inr ⟨x, u, hbn, hcur, hnr⟩)

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA

/-- A pinned or cyclic mutable borrow node: the nodes whose contents `pinned_dead_forms` ranges
    over (the value-level body of `Env.EntersPinnedContent`). -/
def Value.PinnedOrCyclicNode (u : Value) : Prop :=
  (∃ ℓ α₀ β τ_p_0 τ_p τ_c v, u = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v) ∨
    (∃ ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v, u = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v)

/-- **`dead_forms(𝒟, Δ, Γ, H, Ω)` of a simulation state** (`doc/Proofs/llbca.typ`, § Self-referential
    values; derived, not a field of `Env.SimInvariant`): from the well-formedness of `Ω_H`,
    `hidden_wf(Γ, Ω_H)` with its third conjunct over the held values, and `var_frozen(Γ, Ω_H)`, by
    `Env.DeadForms.of_stateLocal` (up to `Env.imageResidue_TODO`). -/
theorem Env.SimInvariant.deadForms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.DeadForms D Δ Γ held Ω :=
  Env.DeadForms.of_stateLocal h.core.wellFormedAndLive.toWellFormed h.hiddenWf h.varFrozen
    h.core.wellFormedAndLive.allLive (fun _ hv _ hz => h.hiddenWfHeld.not_mem hv hz)

end BorrowCheck.LLBCA

end
