module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

@[expose] public section

/-!
# `outer_anchor` at a call entry (round m151D)

At a call entry every named binding of the caller (`source`, the caller's environment with the
held arguments) becomes a binding of a frame below the callee's current one. The stored
conjunct `Env.OuterAnchStoredP_m155I` of the callee (`target`, in `Γ.freeze`) is produced from
the following facts, read on the root at the configuration of the peeled root taken back through
the wrapper layers (round m160A: `Read.peelW_back_vis_m160A`, `Value.unwrap_m160A`):
* OAV: the initial lifetime of a mutable borrow at a configuration is valid in the caller, so
  live (then frozen in the callee) or hidden; a hidden one is protected in the caller by
  `hidden_pinned` 2 (a configuration path is pinnable, `Value.anchPinnable_m151D`), hence
  frozen-reached in the callee (m147D's `Env.oav_callEntry_m147D`; through wrappers,
  `Value.anchPinnableP_m160A`);
* (C1′): a cyclic mutable loan is excluded by `closed_cycles`; a live lifetime is frozen in the
  callee; a hidden lifetime is frozen in the caller's context when the root is in an outer frame
  of the caller (the caller's own `outer_anchor`), and impossible when the root is in the caller's
  current frame (round m159D, m155I's `Env.anchDirectEntry_false_m155I`: the anchor's loan type is
  free of hidden lifetimes, while the child's BC view keeps a hidden one on a root loan layer
  through BC subtyping; through wrapper layers, m158I's `Env.anchDirectEntryP_false_m158I`).
-/

namespace BorrowCheck.LLBCA

/-- A named binding is in the current frame or in an outer one. -/
theorem Env.mem_cur_or_out_m151D {Ω : Env} {p : Binder × Value} (h : p ∈ Ω.bindings) :
    p ∈ Ω.curFrame.bindings ∨ p ∈ Ω.outFrames.bindings := by
  rw [Env.bindings_eq_curFrame_append, List.mem_append] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (by rw [Env.outFrames_bindings]; exact h)

/-! ### The hidden case of (C1′) at the entry is empty (round m159D, from m155I)

The hidden lifetimes `U` of `Γ^Ω` are up-closed in `Γ^Ω` (a constraint with a hidden shorter side
has a hidden longer side; `UClosed_m154D`, copied from m145I). A loan-like direct child of a visible
activated reserved loan with a hidden initial lifetime carries a lifetime of `U` on a loan layer at
the root of its BC view (`Value.anchChild_rootU_m155I`; a hidden loan is excluded by validity); BC
subtyping keeps such a layer (`rootU_subtype_m155I`, a mutual induction over the `Subtype` /
`Forgettable` rules: the rules that could lose it — Subtype-Bot, Subtype-MutableBorrow-Dead-Right,
Subtype-SharedBorrow-Dead-Right — ask `Forgettable … false` of their source, which a root loan
layer of a live lifetime refuses); the child is typed at the anchor's loan type `mut_loan(β, τ_f)`,
which is free of hidden lifetimes (`hidden_wf`). So the premises are contradictory
(`Env.anchDirectEntry_false_m155I`, m155I's `Tests/M155IRootSlackScratch.lean`), and the former
residue row `anchDirectEntry_m147D` is gone. -/

/-- `Γ` is closed for `U` (copy of m145I's `UClosed_m145I`): the lifetimes of `U` are live and a
    constraint whose shorter side is in `U` has its longer side in `U`. -/
def UClosed_m154D (U : Set Lifetime) (Γ : BC.LftCtx) : Prop :=
  (∀ u ∈ U, u ∈ Γ.live) ∧ ∀ c ∈ Γ.constraints, c.shorter ∈ U → c.longer ∈ U

theorem UClosed_m154D.le {U : Set Lifetime} {Γ : BC.LftCtx} (hU : UClosed_m154D U Γ)
    {x y : Option Lifetime} (h : BC.LftLe Γ x y) :
    ∀ u, x = some u → u ∈ U → ∃ c, y = some c ∧ c ∈ U := by
  induction h with
  | refl heq =>
      intro u hx hu
      subst heq
      exact ⟨u, hx, hu⟩
  | assum hc =>
      intro u hx hu
      cases hx
      exact ⟨_, rfl, hU.2 _ hc hu⟩
  | trans _ _ ih₁ ih₂ =>
      intro u hx hu
      obtain ⟨c, rfl, hc⟩ := ih₁ u hx hu
      exact ih₂ c rfl hc
  | deadLe hd =>
      intro u hx hu
      subst hx
      cases hd with
      | dead he hn =>
          cases he
          exact absurd (hU.1 _ hu) hn
      | emptyDead he => cases he

theorem UClosed_m154D.kill {U : Set Lifetime} {Γ : BC.LftCtx} (hU : UClosed_m154D U Γ)
    {a : Option Lifetime} (ha : ∀ c, a = some c → c ∉ U) : UClosed_m154D U (Γ.killOpt a) := by
  cases a with
  | none => exact hU
  | some c =>
      refine ⟨fun u hu => ?_, fun k hk hs => ?_⟩
      · simp only [BC.LftCtx.killOpt, BC.LftCtx.kill, Finset.mem_filter, Finset.mem_singleton,
          exists_eq_left]
        refine ⟨hU.1 u hu, fun hle => ?_⟩
        obtain ⟨c', hc', hm⟩ := hU.le hle u rfl hu
        cases hc'
        exact ha c rfl hm
      · simp only [BC.LftCtx.killOpt, BC.LftCtx.kill, Finset.mem_filter] at hk
        exact hU.2 k hk.1 hs

/-- A lifetime of `U` is not dead in a context closed for `U`. -/
theorem UClosed_m154D.not_dead {U : Set Lifetime} {Γ : BC.LftCtx} (hU : UClosed_m154D U Γ)
    {u : Lifetime} (hu : u ∈ U) : ¬ BC.LftDead Γ (some u) := by
  intro hd
  cases hd with
  | dead he hn =>
      cases he
      exact hn (hU.1 _ hu)
  | emptyDead he => cases he

/-- The hidden lifetimes and upward-target closure in `Γ` are up-closed in `Γ^Ω`. -/
theorem Env.hctx_uclosed_m154D {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) :
    UClosed_m154D {u | u ∈ Ω.hidden ∨ ∃ c ∈ Ω.upConstraints, BC.LftLe Γ (some c.longer) (some u)}
      (Env.hctx Γ Ω) := by
  refine ⟨fun u hu => ?_, fun c hc hs => ?_⟩
  · rcases hu with hu | ⟨cu, hcu, hle⟩
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hu)
    · exact Finset.mem_union_left _ (hle.live (hup.1 cu hcu).2)
  · rcases hs with hs | ⟨cu, hcu, hle⟩
    · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨hcu, -, -, -⟩
      · exfalso
        have hl : c.shorter ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hs,
            Finset.mem_union_left _ (Γ.liveValid c hc).1⟩
        rw [hhw.2.1] at hl
        simp at hl
      · exact .inl (Env.mem_hidden_of_mem_anchors ha)
      · exact .inr ⟨c, hcu, .reflOld rfl⟩
    · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨hcu', -, -, -⟩
      · exact .inr ⟨cu, hcu, .trans hle (.assum hc)⟩
      · exact .inl (Env.mem_hidden_of_mem_anchors ha)
      · exact .inr ⟨c, hcu', .reflOld rfl⟩

section RootU

open BorrowCheck.BC

/-- A loan layer at the root of `τ` (below loan layers and conditionals) carries a lifetime of
    `U`. -/
def RootU_m155I (U : Set Lifetime) : BC.Ty → Prop
  | .mutLoan α τ => (∃ a ∈ U, α = some (BC.LftVar.free a)) ∨ RootU_m155I U τ
  | .shrLoan _ τ => RootU_m155I U τ
  | .resLoan _ _ _ β τf => (∃ a ∈ U, β = some (BC.LftVar.free a)) ∨ RootU_m155I U τf
  | .ifThenElse _ τ₀ τ₁ => RootU_m155I U τ₀ ∨ RootU_m155I U τ₁
  | _ => False

/-- A root loan layer of `U` names a lifetime of `U`. -/
theorem RootU_m155I.lifetimes {U : Set Lifetime} : ∀ {τ : BC.Ty}, RootU_m155I U τ →
    ∃ c ∈ τ.lifetimes, c ∈ U
  | .mutLoan α τ, h => by
      simp only [RootU_m155I] at h
      rcases h with ⟨a, ha, rfl⟩ | h
      · exact ⟨a, by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?], ha⟩
      · obtain ⟨c, hc, hcU⟩ := RootU_m155I.lifetimes h
        exact ⟨c, by simp [BC.Ty.lifetimes, hc], hcU⟩
  | .shrLoan α τ, h => by
      simp only [RootU_m155I] at h
      obtain ⟨c, hc, hcU⟩ := RootU_m155I.lifetimes h
      exact ⟨c, by simp [BC.Ty.lifetimes, hc], hcU⟩
  | .resLoan α τp τc β τf, h => by
      simp only [RootU_m155I] at h
      rcases h with ⟨a, ha, rfl⟩ | h
      · exact ⟨a, by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?], ha⟩
      · obtain ⟨c, hc, hcU⟩ := RootU_m155I.lifetimes h
        exact ⟨c, by simp [BC.Ty.lifetimes, hc], hcU⟩
  | .ifThenElse s τ₀ τ₁, h => by
      simp only [RootU_m155I] at h
      rcases h with h | h
      · obtain ⟨c, hc, hcU⟩ := RootU_m155I.lifetimes h
        exact ⟨c, by simp [BC.Ty.lifetimes, hc], hcU⟩
      · obtain ⟨c, hc, hcU⟩ := RootU_m155I.lifetimes h
        exact ⟨c, by simp [BC.Ty.lifetimes, hc], hcU⟩
  | .lit _, h | .var _, h | .mutBorrow .., h | .shrBorrow .., h | .resBorrow .., h | .box _, h
  | .tuple _, h | .adt .., h | .cons .., h | .bot _, h | .fnPtr .., h | .symbolic .., h => by
      simp [RootU_m155I] at h

theorem ofOpt_eq_some_free_m155I {α : Option Lifetime} {a : Lifetime} :
    ((α >>= fun x => pure (BC.LftVar.free x)) : Option BC.LftVar) = some (BC.LftVar.free a) ↔
      α = some a := by
  cases α with
  | none => simp
  | some b => simp

theorem rootU_not_replaceDead_fnPtr_m155I {U : Set Lifetime} {Γ : BC.LftCtx} {γ : Lifetime}
    {τ : BC.Ty} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ' : BC.Ty}
    (h : RootU_m155I U τ) (hrd : BC.Ty.replaceDead Γ γ τ = .fnPtr n C τs τ') : False := by
  cases τ with
  | mutLoan | shrLoan | resLoan | ifThenElse =>
      simp [BC.Ty.replaceDead, BC.Ty.mapOptLifetimes] at hrd
  | lit | var | mutBorrow | shrBorrow | resBorrow | box | tuple | adt | cons | bot | fnPtr
  | symbolic | variants =>
      simp [RootU_m155I] at h

local macro "vac_m155I" : tactic =>
  `(tactic| (intros; rename_i hroot; subst_vars; simp [RootU_m155I] at hroot))

/-- **BC subtyping keeps a root loan layer of an up-closed set `U`** (and a type with such a layer
    is not forgettable outside a borrow). -/
theorem rootU_subtype_m155I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ τ' : BC.Ty} (h : BC.Subtype D Δ Γ Α τ τ') :
    ∀ (U : Set Lifetime), UClosed_m154D U Γ → RootU_m155I U τ → RootU_m155I U τ' := by
  refine BC.Subtype.recSub
    (motive_1 := fun Γ _ τ τ' _ =>
      ∀ (U : Set Lifetime), UClosed_m154D U Γ → RootU_m155I U τ → RootU_m155I U τ')
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ _ inside τ _ =>
      inside = false → ∀ (U : Set Lifetime), UClosed_m154D U Γ → RootU_m155I U τ → False)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h
  case refl =>
      intros
      rename_i he U hU hroot
      subst he
      exact hroot
  case transRule =>
      intros
      rename_i ih₀ ih₁ U hU hroot
      exact ih₁ U hU (ih₀ U hU hroot)
  case literalValue => vac_m155I
  case mutBorrow => vac_m155I
  case shrBorrow => vac_m155I
  case mutLoan =>
      intros
      rename_i he₀ he₁ hle _ ih U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I, ofOpt_eq_some_free_m155I] at hroot ⊢
      rcases hroot with ⟨a, ha, rfl⟩ | hr
      · obtain ⟨c, rfl, hc⟩ := hU.le hle a rfl ha
        exact .inl ⟨c, hc, rfl⟩
      · exact .inr (ih U hU hr)
  case shrLoan =>
      intros
      rename_i he₀ he₁ _ _ ih U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I] at hroot ⊢
      exact ih U hU hroot
  case resBorrow => vac_m155I
  case resBorrowActivate => vac_m155I
  case resBorrowRight => vac_m155I
  case resLoan =>
      intros
      rename_i he₀ he₁ _ hle _ _ _ _ _ ihf U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I, ofOpt_eq_some_free_m155I] at hroot ⊢
      rcases hroot with ⟨a, ha, rfl⟩ | hr
      · obtain ⟨c, rfl, hc⟩ := hU.le hle a rfl ha
        exact .inl ⟨c, hc, rfl⟩
      · exact .inr (ihf U hU hr)
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I] at hroot ⊢
      exact hroot
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I] at hroot ⊢
      exact hroot
  case shrLoanSubsumed =>
      intros
      rename_i he₀ he₁ _ _ _ ih U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I] at hroot
      exact ih U hU hroot
  case box => vac_m155I
  case tuple => vac_m155I
  case bot =>
      intros
      rename_i he₀ _ _ _ ihf U hU hroot
      subst he₀
      exact (ihf rfl U hU hroot).elim
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hd _ ih U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I, ofOpt_eq_some_free_m155I] at hroot
      rcases hroot with ⟨a, ha, rfl⟩ | hr
      · exact absurd hd (hU.not_dead ha)
      · exact ih U hU hr
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ _ _ ih U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I] at hroot
      exact ih U hU hroot
  case mutLoanRightForget =>
      intros
      rename_i he₀ he₁ _ _ ih _ U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I, ofOpt_eq_some_free_m155I]
      refine Classical.byCases (fun hα => Or.inl hα) (fun hα => Or.inr ?_)
      exact ih U (hU.kill fun c hc hcU => hα ⟨c, hcU, hc⟩) hroot
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ _ ih U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I]
      exact .inr (ih U hU hroot)
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I]
      exact ih U hU hroot
  case mutBorrowDeadRight =>
      intros
      rename_i he₀ _ _ _ _ _ ihf U hU hroot
      subst he₀
      exact (ihf rfl U hU hroot).elim
  case shrBorrowDeadRight =>
      intros
      rename_i he₀ _ _ _ _ ihf U hU hroot
      subst he₀
      exact (ihf rfl U hU hroot).elim
  case adt => vac_m155I
  case cons => vac_m155I
  case consAdt => vac_m155I
  case adtStruct => vac_m155I
  case fnPtr =>
      intros
      rename_i hrd _ _ _ _ _ _ _ _ _ _ _ _ _ U hU hroot
      exact (rootU_not_replaceDead_fnPtr_m155I hroot hrd).elim
  case symbolicElim => vac_m155I
  case symbolicSubtype => vac_m155I
  case ifThenElse =>
      intros
      rename_i he₀ he₁ _ _ ih₀ ih₁ U hU hroot
      subst he₀
      subst he₁
      simp only [RootU_m155I] at hroot ⊢
      exact hroot.imp (ih₀ U hU) (ih₁ U hU)
  case variants => vac_m155I
  case consVariants => vac_m155I
  case variantsCons => vac_m155I
  case variantsAdt => vac_m155I
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype =>
      intros
      rename_i _ _ ihs ihf hin U hU hroot
      exact ihf hin U hU (ihs U hU hroot)
  case fVar => vac_m155I
  case fBox => vac_m155I
  case fTuple => vac_m155I
  case fLit => vac_m155I
  case fMutBorrow => vac_m155I
  case fShrBorrow => vac_m155I
  case fMutLoan =>
      intros
      rename_i he _ hc ih hin U hU hroot
      subst he
      simp only [RootU_m155I, ofOpt_eq_some_free_m155I] at hroot
      rcases hroot with ⟨a, ha, rfl⟩ | hr
      · rcases hc with hc | hc
        · rw [hin] at hc
          cases hc
        · exact hU.not_dead ha hc
      · exact ih hin U hU hr
  case fShrLoan =>
      intros
      rename_i he _ _ ih hin U hU hroot
      subst he
      simp only [RootU_m155I] at hroot
      exact ih hin U hU hroot
  case fResBorrow => vac_m155I
  case fResLoan =>
      intros
      rename_i he _ _ _ ih₂ hin U hU hroot
      subst he
      simp only [RootU_m155I] at hroot
      exact ih₂ hin U hU (by simpa only [RootU_m155I] using hroot)
  case fAdt => vac_m155I
  case fCons => vac_m155I
  case fStruct => vac_m155I
  case fBot => vac_m155I
  case fFnPtr => vac_m155I
  case fSymbolic => vac_m155I
  case fIfThenElse =>
      intros
      rename_i he _ _ ih₀ ih₁ hin U hU hroot
      subst he
      simp only [RootU_m155I] at hroot
      exact hroot.elim (ih₀ hin U hU) (ih₁ hin U hU)
  case fVariants => vac_m155I

/-- A loan-like direct child with an initial lifetime in `U` has a root loan layer of `U` in its
    BC view (twin of `Value.anchChild_sees_m154D`). -/
theorem Value.anchChild_rootU_m155I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {U : Set Lifetime} (hU : UClosed_m154D U Γ)
    {c : Value} {α₀ : Lifetime} (hwf : c.WellFormed D Δ Γ Α allowDead)
    (hl : c.anchChildLft_m151D = some α₀) (hα : α₀ ∈ U) : RootU_m155I U c.toBC := by
  cases c with
  | mutLoan vis ℓ α₀' α τ τs =>
      simp only [Value.anchChildLft_m151D, Option.some.injEq] at hl
      subst hl
      obtain ⟨hle, hvis, -⟩ := hwf
      have hsU : α ∈ U := by
        obtain ⟨s, hs, hsU⟩ := hU.le hle _ rfl hα
        rw [Option.some.inj hs]
        exact hsU
      cases vis with
      | false => exact absurd (hvis rfl) (hU.not_dead hsU)
      | true =>
          simp only [Value.toBC, RootU_m155I]
          exact .inl ⟨α, hsU, rfl⟩
  | virtualMutLoan α₀' α w τ τs =>
      simp only [Value.anchChildLft_m151D, Option.some.injEq] at hl
      subst hl
      obtain ⟨-, hle, -⟩ := hwf
      have hsU : α ∈ U := by
        obtain ⟨s, hs, hsU⟩ := hU.le hle _ rfl hα
        rw [Option.some.inj hs]
        exact hsU
      simp only [Value.toBC, RootU_m155I]
      exact .inl ⟨α, hsU, rfl⟩
  | resLoan rsv ℓ α₀' α τ_p v_c vis β₀ β τ_f τs =>
      simp only [Value.anchChildLft_m151D, Option.some.injEq] at hl
      subst hl
      obtain ⟨-, hle₁, hle₀, -, -, -, -, -, hvis, -⟩ := hwf
      obtain ⟨s, rfl, hsU⟩ := hU.le (hle₀.trans hle₁) _ rfl hα
      cases rsv with
      | true =>
          simp only [Value.toBC, RootU_m155I, ofOpt_eq_some_free_m155I]
          exact .inl ⟨s, hsU, rfl⟩
      | false =>
          cases vis with
          | false => exact absurd (hvis rfl) (hU.not_dead hsU)
          | true =>
              simp only [Value.toBC, RootU_m155I, ofOpt_eq_some_free_m155I]
              exact .inl ⟨s, hsU, rfl⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      simp only [Value.anchChildLft_m151D, Option.some.injEq] at hl
      subst hl
      obtain ⟨hle, hvis, -⟩ := hwf
      have hsU : β ∈ U := by
        obtain ⟨s, hs, hsU⟩ := hU.le hle _ rfl hα
        rw [Option.some.inj hs]
        exact hsU
      cases vis with
      | false => exact absurd (hvis rfl) (hU.not_dead hsU)
      | true =>
          simp only [Value.toBC, RootU_m155I]
          exact .inl ⟨β, hsU, rfl⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan
  | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt
  | fnPtr | ifThenElse | bot | deadMutBorrow | deadShrBorrow | cyclicMutLoan | variants =>
      simp [Value.anchChildLft_m151D] at hl

/-- **The premises of the former row `anchDirectEntry_m147D` are contradictory** (without its
    root-slack premise `hslack`; round m155I, ported in round m159D): in
    a named binding of a well-formed environment with `hidden_wf`, a visible activated reserved
    loan has no loan-like direct child with a hidden initial lifetime. So (C1′) at a call entry
    needs no row: the hidden case of `Env.outerAnch_entry_m151D` is empty. -/
theorem Env.anchDirectEntry_false_m155I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {root c : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {α₀ : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (hm : (BC.Binder.named x, root) ∈ Ω.bindings) (hvis : root.VisibleAlong Q)
    (hr : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hl : c.anchChildLft_m151D = some α₀) (hh : α₀ ∈ Ω.hidden) : False := by
  have hD : D.WellFormed := hwf.declsWf
  have hU := Env.hctx_uclosed_m154D hhw hup
  obtain ⟨Α, hwfA⟩ := (hwf.bindingsWf _ hm).read hr
  obtain ⟨-, -, hwfc, hty⟩ := hwfA
  have hroot := Value.anchChild_rootU_m155I hU hwfc hl (.inl hh)
  obtain ⟨l, hlt, hlU⟩ := (rootU_subtype_m155I hty _ hU hroot).lifetimes
  have hsub := Read.toBC_lifetimes_subset hr hvis
  have hin : l ∈ root.toBC.lifetimes := hsub (by
    simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hlt ⊢
    rcases hlt with h | h
    · exact .inl (.inr h)
    · exact .inr h)
  rcases hlU with hlh | ⟨cu, hcu, hle⟩
  · have h0 := hhw.2.2.left x root hm
    have : l ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hlh, hin⟩
    rw [h0] at this
    simp at this
  · exact hup.2.1 cu hcu l hle x root hm hin

end RootU

/-! ### (C1′) at the entry through wrapper layers (round m158I, ported in round m160A)

The peeled form asks (C1′) of the loan-like node below the shared-loan and conditional layers of
an anchor's direct child: the hidden case is empty there too (the wrappers are typed in the same
context and their BC views keep the root loan layer). -/

/-- `c₀` is reached from `c` through shared-loan and conditional layers only. -/
inductive Value.WrapChain_m158I : Value → Value → Prop
  | refl (c : Value) : Value.WrapChain_m158I c c
  | shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v c₀ : Value} :
      Value.WrapChain_m158I v c₀ → Value.WrapChain_m158I (.shrLoan vis ℓ α v) c₀
  | ite {s : SymbolicId} {b : Bool} {v : Value} {τ₀ τ : BC.Ty} {c₀ : Value} :
      Value.WrapChain_m158I v c₀ → Value.WrapChain_m158I (.ifThenElse s b v τ₀ τ) c₀

/-- The loan-like root of the peeled child is reached through a wrapper chain. -/
theorem Value.peelW_childLft_m158I : ∀ (c : Value) {α₀ : Lifetime},
    c.peelW_m155I.anchChildLft_m151D = some α₀ →
    ∃ c₀, c.WrapChain_m158I c₀ ∧ c₀.anchChildLft_m151D = some α₀
  | .shrLoan vis ℓ α v, α₀, h => by
      simp only [Value.peelW_m155I] at h
      obtain ⟨c₀, hc, hl⟩ := Value.peelW_childLft_m158I v h
      exact ⟨c₀, .shrLoan hc, hl⟩
  | .ifThenElse s b v τ₀ τ, α₀, h => by
      simp only [Value.peelW_m155I] at h
      obtain ⟨c₀, hc, hl⟩ := Value.peelW_childLft_m158I v h
      exact ⟨c₀, .ite hc, hl⟩
  | .mutLoan vis ℓ a₀ a τ τs, α₀, h =>
      ⟨_, .refl _, by simpa [Value.peelW_m155I, Value.anchChildLft_m151D] using h⟩
  | .virtualMutLoan a₀ a w τ τs, α₀, h =>
      ⟨_, .refl _, by simpa [Value.peelW_m155I, Value.anchChildLft_m151D] using h⟩
  | .resLoan rsv ℓ a₀ a τ w vis b₀ b τf τs, α₀, h =>
      ⟨_, .refl _, by simpa [Value.peelW_m155I, Value.anchChildLft_m151D] using h⟩
  | .cyclicResLoan vis ℓ Α_c b₀ b τf τs w, α₀, h =>
      ⟨_, .refl _, by simpa [Value.peelW_m155I, Value.anchChildLft_m151D] using h⟩
  | .lit .., _, h | .var .., _, h | .tuple .., _, h | .mutBorrow .., _, h
  | .cyclicMutBorrow .., _, h | .pinnedMutBorrow .., _, h | .fakeMutLoan .., _, h
  | .shrBorrow .., _, h | .resBorrow .., _, h | .activatedResBorrow .., _, h
  | .cyclicResBorrow .., _, h | .activatedResLoan .., _, h | .box .., _, h | .adt .., _, h
  | .fnPtr .., _, h | .cyclicMutLoan .., _, h | .bot none _, _, h | .bot (some _) _, _, h
  | .variants .., _, h
  | .deadMutBorrow _ _ _ _ _ none, _, h | .deadMutBorrow _ _ _ _ _ (some _), _, h
  | .deadShrBorrow _ _ _ none, _, h | .deadShrBorrow _ _ _ (some _), _, h => by
      simp [Value.peelW_m155I, Value.anchChildLft_m151D] at h

/-- m155's `Value.anchChild_rootU_m155I` through a wrapper chain: a loan-like node with an
    initial lifetime of `U` below shared-loan and conditional layers still puts a loan layer of
    `U` at the root of the BC view. -/
theorem Value.wrapChain_rootU_m158I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {allowDead : Bool} {U : Set Lifetime} (hU : UClosed_m154D U Γ)
    {c c₀ : Value} {α₀ : Lifetime} (hch : c.WrapChain_m158I c₀)
    (hl : c₀.anchChildLft_m151D = some α₀) (hα : α₀ ∈ U) :
    ∀ {Α : BC.LftSet}, c.WellFormed D Δ Γ Α allowDead → RootU_m155I U c.toBC := by
  induction hch with
  | refl c =>
      intro Α hwf
      exact Value.anchChild_rootU_m155I hU hwf hl hα
  | @shrLoan vis ℓ α v c₀ _ ih =>
      intro Α hwf
      unfold Value.WellFormed at hwf
      have h := ih hl hwf.right
      cases vis with
      | true => simpa only [Value.toBC, RootU_m155I] using h
      | false => simpa only [Value.toBC] using h
  | @ite s b v τ₀ τ c₀ _ ih =>
      intro Α hwf
      unfold Value.WellFormed at hwf
      have h := ih hl hwf.left
      cases b with
      | true =>
          simp only [Value.toBC, if_true, RootU_m155I]
          exact .inl h
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false, RootU_m155I]
          exact .inr h

/-- **(C1′) of the peeled form at a call entry, hidden case: empty.** In a named binding of a
    well-formed environment with `hidden_wf`, a visible activated reserved loan has no loan-like
    node with a hidden initial lifetime below wrapper layers of its direct child. -/
theorem Env.anchDirectEntryP_false_m158I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {root c : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {α₀ : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (hm : (BC.Binder.named x, root) ∈ Ω.bindings) (hvis : root.VisibleAlong Q)
    (hr : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hl : c.peelW_m155I.anchChildLft_m151D = some α₀) (hh : α₀ ∈ Ω.hidden) : False := by
  have hD : D.WellFormed := hwf.declsWf
  have hU := Env.hctx_uclosed_m154D hhw hup
  obtain ⟨c₀, hch, hl₀⟩ := Value.peelW_childLft_m158I c hl
  obtain ⟨Α, hwfA⟩ := (hwf.bindingsWf _ hm).read hr
  obtain ⟨-, -, hwfc, hty⟩ := hwfA
  have hroot := Value.wrapChain_rootU_m158I hU hch hl₀ (.inl hh) hwfc
  obtain ⟨l, hlt, hlU⟩ := (rootU_subtype_m155I hty _ hU hroot).lifetimes
  have hsub := Read.toBC_lifetimes_subset hr hvis
  have hin : l ∈ root.toBC.lifetimes := hsub (by
    simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hlt ⊢
    rcases hlt with h | h
    · exact .inl (.inr h)
    · exact .inr h)
  rcases hlU with hlh | ⟨cu, hcu, hle⟩
  · have h0 := hhw.2.2.left x root hm
    have : l ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hlh, hin⟩
    rw [h0] at this
    simp at this
  · exact hup.2.1 cu hcu l hle x root hm hin

/-- **`outer_anchor` at a call entry** (peeled stored form, round m160A). -/
theorem Env.outerAnch_entry_m151D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Env} (hD : D.WellFormed)
    (hwf : Env.WellFormedAndLive D Δ Γ source) (hhw : Env.HiddenWf Γ source)
    (hup : Env.UpWf Γ source)
    (hcc : source.ClosedCycles) (hp2 : Env.HiddenPinned2 Γ source)
    (hst : Env.OuterAnchStoredP_m155I Γ source)
    (hmemT : ∀ x root, (BC.Binder.named x, root) ∈ target.outFrames.bindings →
      (BC.Binder.named x, root) ∈ source.bindings)
    (hlive : ∀ a ∈ Γ.live, a ∈ (Env.hctx Γ.freeze target).frozen)
    (hprot : ∀ a ∈ Env.prot Γ source, a ∈ (Env.hctx Γ.freeze target).frozen)
    (hfr : (Env.hctx Γ source).frozen ⊆ (Env.hctx Γ.freeze target).frozen) :
    Env.OuterAnchStoredP_m155I Γ.freeze target := by
  intro x root hmT
  have hmS := hmemT x root hmT
  have hval : root.AllValidLifetimes (Env.hctx Γ source) := hwf.allLive _ hmS
  have hcl : root.UnfoldedClean := UnfoldedClean.of_wellFormed hD (hwf.bindingsWf _ hmS)
  have hl : ∀ {a : Lifetime}, BC.LftLive (Env.hctx Γ source) a → a ∈ Γ.live ∨ a ∈ source.hidden :=
    fun h => (Env.hctx_live_mem_iff _ _ _).mp h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmS
  have hlook : source.lookup j = some root := by simp [Env.lookup, hj]
  refine ⟨?_, ?_⟩
  · intro Q' a τ_p₁ τ_c₁ β τ_f c' hvis' hr'
    rcases Env.mem_cur_or_out_m151D hmS with hcur | hout
    · /- the caller's current frame: the anchor and the loan-like node below the wrappers of its
         direct child, read back on the root -/
      obtain ⟨Q, xa, hrQ, hvQ, hpx, h1, h2⟩ := Read.peelW_back_vis_m160A hr' hvis'
      obtain ⟨c, rfl, rfl⟩ := (Value.peelW_inv_m160A h1 h2).left a τ_p₁ τ_c₁ β τ_f c' hpx
      obtain ⟨Z, c₀, hrZ, -, hcZ, hp0, h1c, h2c⟩ := Value.unwrap_m160A c
      rw [← hp0]
      refine (Value.head_peelW_m160A h1c h2c).right.right.right _ ?_
      have hvc : c₀.AllValidLifetimes (Env.hctx Γ source) :=
        Value.AllValidLifetimes.read hval (hrQ.append ((Read.cons_iff (e := .loan)).mpr
          ⟨_, rfl, hrZ⟩))
      have key : ∀ α₀, c₀.anchChildLft_m151D = some α₀ → BC.LftLive (Env.hctx Γ source) α₀ →
          α₀ ∈ (Env.hctx Γ.freeze target).frozen := by
        intro α₀ hcl' hα
        rcases hl hα with h | h
        · exact hlive α₀ h
        · refine (Env.anchDirectEntryP_false_m158I hwf hhw hup hmS hvQ hrQ ?_ h).elim
          rw [← hp0, Value.anchChildLft_peelW_m160A h1c h2c]
          exact hcl'
      cases c₀ with
      | mutLoan vis ℓ α₀ α τ τs =>
          exact key α₀ rfl (by unfold Value.AllValidLifetimes at hvc; exact hvc.left)
      | virtualMutLoan α₀ α w τ τs =>
          exact key α₀ rfl (by unfold Value.AllValidLifetimes at hvc; exact hvc.left)
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β' τ τs =>
          exact key α₀ rfl (by unfold Value.AllValidLifetimes at hvc; exact hvc.left)
      | cyclicResLoan vis ℓ Α_c β₀ β' τ τs v_c =>
          exact key β₀ rfl (by unfold Value.AllValidLifetimes at hvc; exact hvc.left)
      | cyclicMutLoan vis ℓ Α_c α τ τs =>
          exact (hcc.not_anchChild_cyclicP_m160A hj hvQ hrQ hcZ hrZ).elim
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan
      | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt
      | fnPtr | ifThenElse | bot | deadMutBorrow | deadShrBorrow | variants => trivial
    · /- the caller's outer frames: the caller's own `outer_anchor` -/
      exact Value.anchChildOk_mono_m151D (fun _ ha => hfr ha)
        ((hst x root hout).child Q' a τ_p₁ τ_c₁ β τ_f c' hvis' hr')
  · intro Q' a τ_p₁ τ_c₁ β τ_f γ v' R' ℓ α₀ α τ_p_0 τ_p w' hvis' hrK' hR' hrM'
    rcases Env.mem_cur_or_out_m151D hmS with hcur | hout
    · /- the caller's current frame: the configuration read back on the root -/
      obtain ⟨Q, xa, hrQ, hvQ, hpx, h1, h2⟩ := Read.peelW_back_vis_m160A hrK' hvis'
      obtain ⟨c, rfl, hcp⟩ := (Value.peelW_inv_m160A h1 h2).left a τ_p₁ τ_c₁ β τ_f _ hpx
      obtain ⟨Z, c₀, hrZ, hvZ, -, hp0, h1c, h2c⟩ := Value.unwrap_m160A c
      rw [hcp] at hp0
      obtain ⟨v₀, rfl, rfl⟩ := (Value.peelW_inv_m160A h1c h2c).right.left γ v' hp0
      obtain ⟨R, m, hrR, hvR, hpm, h1m, h2m⟩ :=
        Read.peelW_back_vis_m160A hrM' hR'.visibleAlong_m151D
      obtain ⟨w, rfl, -⟩ := (Value.peelW_inv_m160A h1m h2m).right.right ℓ α₀ α τ_p_0 τ_p w' hpm
      have hrd : Read root (Q ++ .loan :: (Z ++ .loan :: R)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
        hrQ.append (Read.cons_iff.mpr ⟨_, rfl, hrZ.append (Read.cons_iff.mpr ⟨_, rfl, hrR⟩)⟩)
      have hvT : c.VisibleAlong (Z ++ .loan :: R) :=
        (Read.visibleAlong_append hrZ _).mpr ⟨hvZ, Value.visibleAlong_cons.mpr ⟨_, rfl, hvR⟩⟩
      have hvm := Value.AllValidLifetimes.read hval hrd
      unfold Value.AllValidLifetimes at hvm
      rcases hl hvm.left with h | h
      · exact hlive α₀ h
      · exact hprot α₀ (hp2 ⟨j, Q ++ .loan :: (Z ++ .loan :: R)⟩ ℓ α₀ α τ_p_0 τ_p w
          (.base hlook hrd) ⟨x, root, hj, Value.anchPinnableP_m160A hcl hvQ hrQ hvT⟩ h)
    · /- the caller's outer frames: the caller's own `outer_anchor` -/
      exact hfr ((hst x root hout).mb Q' a τ_p₁ τ_c₁ β τ_f γ v' R' ℓ α₀ α τ_p_0 τ_p w' hvis'
        hrK' hR' hrM')

end BorrowCheck.LLBCA

end
