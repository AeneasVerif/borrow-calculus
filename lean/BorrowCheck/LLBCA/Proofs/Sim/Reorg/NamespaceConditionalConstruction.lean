module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitPhi
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenFold
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.NestedReadRelocation
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.IteShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private def scalarSingleton (lit : BC.Literal.Val) : BC.Ty → Prop
  | .lit l | .symbolic _ l => l = .val lit
  | .mutLoan _ v | .shrLoan _ v => scalarSingleton lit v
  | .resLoan _ _ _ _ f => scalarSingleton lit f
  | .ifThenElse _ t f => scalarSingleton lit t ∧ scalarSingleton lit f
  | _ => False

private theorem scalarSingleton_backward {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {v w : BC.Ty} (h : BC.SharedSubtype D Δ Γ v w)
    {lit : BC.Literal.Val} (hw : scalarSingleton lit w) :
    scalarSingleton lit v := by
  have hₘ : BC.SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : BC.LftSet) = Α at hₘ
  induction hₘ using BC.SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | refl he => exact he ▸ hw
  | transRule h₀ h₁ ih₀ ih₁ => exact ih₀ (ih₁ hw)
  | literalValue hs ht =>
      subst ht
      rename_i actual
      cases actual with
      | bool | int => cases hw
  | mutBorrow hs ht hl hc hi ih
  | shrBorrow hs ht hl hi ih
  | resBorrow hs ht ha hb hp hc ih
  | resBorrowActivate hs ht hd
  | resBorrowRight hs ht
  | box hs ht hi ih
  | tuple hs ht hn hi ih
  | sharedBot hs ht hc
  | adt hs ht hD hn hl hm hi ih
  | cons hs ht hn hc hm hi ih
  | consAdt hs ht hD hα hn hc hi hf hm hr ihr =>
      subst ht
      cases hw
  | fnPtr _ _ _ ht =>
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Ty.eq_fnPtr_of_mapOptLifetimes ht
      cases hw
  | mutLoan hs ht hl hi ih
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      exact ih hw
  | sharedResLoan hs ht ha hb hc _ hf ihi ihf =>
      subst hs; subst ht
      exact ihf hw
  | sharedResLoanActivate hs ht hd hp hf
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      exact hw
  | mutLoanDeadLeft hs ht hd hi ih
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact ih hw
  | sharedMutLoanRight hs ht hi ih
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact ih hw
  | adtStruct hs ht hd hn hf hi ih _ _ _ =>
      subst ht
      cases hw
  | variants hs ht | consVariants hs ht | variantsCons hs ht | variantsAdt hs ht =>
      subst ht
      cases hw
  | symbolicElim hs ht =>
      subst hs; subst ht
      exact hw
  | symbolicSubtype hs ht hi ih =>
      subst hs; subst ht
      exact ih hw
  | ifThenElse hs ht hi hj ihi ihj =>
      subst hs; subst ht
      exact ⟨ihi hw.1, ihj hw.2⟩
  | covariant | contravariant | invariant => trivial
  | shrLoanSubsumed hs ht _ _ hi ih =>
      subst hs; subst ht
      exact ih hw
  | shrLoanDeadLeft hs ht _ hi ih =>
      subst hs; subst ht
      exact ih hw
  | mutLoanRight hs ht hi ih
  | mutLoanRightForget hs ht hi _ ih =>
      subst hs; subst ht
      exact ih hw
  | bot hs ht _ _ =>
      subst ht
      cases hw
  | mutBorrowDeadRight hs ht _ _ _ _
  | shrBorrowDeadRight hs ht _ _ _ =>
      subst ht
      cases hw
  | sharedMutBorrowDeadRight hs ht _ _
  | sharedShrBorrowDeadRight hs ht _ _ =>
      subst ht
      cases hw
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact hw
  | resLoan hs ht ha hb hp hi hf _ _ ihf =>
      subst hs; subst ht
      exact ihf hw

private theorem SharedSubtypeVT.literal_singleton {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {lv : Literal} {lit : BC.Literal.Val}
    (h : SharedSubtypeVT D Δ Γ (.lit none lv) (.lit (.val lit))) :
    lv.lit = lit := by
  cases h with
  | lit hs ht hi =>
      cases hs
      cases ht
      exact BC.Literal.Ty.val.inj (scalarSingleton_backward hi rfl)
  | var hs | mutBorrow hs | cyclicMutBorrow hs | pinnedMutBorrow hs | folded hs | deadMutBorrow hs
  | shrBorrow hs | deadShrBorrow hs
  | mutLoan hs | virtualMutLoan hs | cyclicMutLoan hs | fakeMutLoan hs
  | virtualMutLoanSkip hs | fakeMutLoanSkip hs | shrLoan hs | resBorrow hs
  | cyclicResBorrow hs | activatedResBorrow hs | activatedResBorrowSkip hs
  | resLoan hs | cyclicResLoan hs | activatedResLoan hs | activatedResLoanSkip hs
  | box hs | tuple hs | botBot hs | botEnter hs | deadShrBorrowEnter hs | deadMutBorrowEnter hs | shrLoanLeft hs
  | adt hs | cons hs | ifThenElseTrue hs | ifThenElseFalse hs | fnPtr hs
  | variants hs | consVariants hs | variantsAdt hs | variantsCons hs =>
      cases hs
  | resBorrowRight ht | resLoanDeadRight ht | bot ht | shrBorrowDeadRight ht | mutBorrowDeadRight ht | mutLoanRight ht
  | shrLoanRight ht =>
      cases ht
  | symbolicElim hs | symbolicSubtype hs =>
      cases hs

private theorem shared_symbolic_singleton_path {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path} {v : Value} {τ : BC.Ty}
    {s : SymbolicId} {lit : BC.Literal.Val}
    (hview : SharedSubtypeVT D Δ Γ v τ)
    (heq : τ = .symbolic s (.val lit))
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid : ∀ x ∈ Ω.hidden, x ∈ Γ.live)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hclosed : Ω.ClosedCycles) (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ v) :
    ∀ π, ∃ vis transparent π', PlaceEval Γ Ω π v [] .immut
      (.lit (some (s, vis)) ⟨transparent, lit⟩) π' := by
  induction hview generalizing s lit ρ with
  | lit hs ht hi | var hs ht hc | mutBorrow hs ht hl hc hi ih
  | cyclicMutBorrow hs ht hl hc hi | deadMutBorrow hs ht hl hc hi
  | pinnedMutBorrow hs ht hl hc hi ih
  | shrBorrow hs ht hl hi | deadShrBorrow hs ht hl hi
  | fakeMutLoan hs ht hl hi ih | shrLoan hs ht hi ih
  | cyclicResBorrow hs ht hl hm hc hi | activatedResBorrow hs ht hi ih
  | resBorrowRight ht hi ih | activatedResLoan hs ht hd hc hi hj ih
  | resLoanDeadRight ht hd hc hi hj ih | box hs ht hi ih | tuple hs ht hn hi ih
  | botBot hs ht hc | bot ht hc | shrBorrowDeadRight ht hc | mutBorrowDeadRight ht hc | mutLoanRight ht hi ih | shrLoanRight ht hi ih
  | adt hs ht hd hα hn hc hi hf hm hj
  | cons hs ht hn hc hm hi ih
  | symbolicElim hs ht hi ih
  | ifThenElseTrue hs ht hi hj ih | ifThenElseFalse hs ht hi hj ih =>
      cases ht.symm.trans heq
  | variants hs ht | consVariants hs ht | variantsAdt hs ht | variantsCons hs ht =>
      cases ht.symm.trans heq
  | fnPtr hs ht => cases ht.symm.trans heq
  | folded hs hne hss =>
      subst heq hs
      obtain ⟨a₀, t₀, rfl⟩ :=
        (Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hread).pinnedHeader_adt
      have hsh := hss.toShape
      simp [BC.Ty.shape] at hsh
  | symbolicSubtype hs ht hi ih =>
      subst hs
      cases ht.symm.trans heq
      have he := hi.literal_singleton
      intro π
      exact ⟨_, _, π, .base rfl (by cases he; rfl)⟩
  | virtualMutLoanSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.virtualMutLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterVirtualMutLoan rfl (Or.inl rfl) hp⟩
  | fakeMutLoanSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.fakeMutLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterFakeMutLoan rfl hp⟩
  | activatedResBorrowSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterActivatedResBorrow rfl hp⟩
  | activatedResLoanSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterActivatedResLoan rfl hp⟩
  | botEnter hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.bot rfl rfl (.base rfl rfl))) (π ++ [PathElem.bot])
      exact ⟨vis, transparent, π', .enterVirtualBottom rfl hp⟩
  | deadMutBorrowEnter hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.deadMutBorrow rfl rfl (.base rfl rfl))) (π ++ [PathElem.bot])
      exact ⟨vis, transparent, π', .enterDeadMutBorrow rfl hp⟩
  | deadShrBorrowEnter hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.deadShrBorrow rfl rfl (.base rfl rfl))) (π ++ [PathElem.bot])
      exact ⟨vis, transparent, π', .enterDeadShrBorrow rfl hp⟩
  | shrLoanLeft hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih heq hwf hhid hcl hval
        (hread.append (.shrLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterSharedLoan rfl (by decide) hp⟩
  | mutLoan hs hl hm hi | virtualMutLoan hs hl hm hi =>
      subst hs
      subst heq
      have hall := hval hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hl).not_live hall.1
      exact (BC.SharedSubtype.usableMutLoan_not_copy hnotDead hi
        (.symbolic rfl) (.symbolic rfl rfl)).elim
  | cyclicMutLoan hs hm hi =>
      subst hs
      subst heq
      exact (sharedView_not_copyable_le hwf hhid hcl hclosed hacyc hread hm hi
        (.symbolic rfl) (.symbolic rfl) (.symbolic rfl)).elim
  | resBorrow hs ha hb hm hc hi =>
      subst hs
      subst heq
      have hall := hval hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hall.1
      exact ((SharedReservedRoot.resBorrow (current := .tuple []) hnotDead hi).copy
        (D' := D) (Δc := Δ.toBC) (.symbolic rfl) (.symbolic rfl rfl)).elim
  | resLoan hs ha hb hc hi hm hj ih =>
      subst hs
      subst heq
      have hall := hval hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hall.2.2.1
      exact ((SharedReservedRoot.resLoan hnotDead hj).copy
        (D' := D) (Δc := Δ.toBC) (.symbolic rfl) (.symbolic rfl rfl)).elim
  | cyclicResLoan hs hb hm hi =>
      subst hs
      subst heq
      have hall := hval hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hall.1
      exact (BC.SharedSubtype.usableMutLoan_not_copy hnotDead hi
        (.symbolic rfl) (.symbolic rfl rfl)).elim

theorem shared_symbolic_singleton_place {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place} {π ρ : Path} {v : Value}
    {s : SymbolicId} {lit : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .immut v π)
    (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.symbolic s (.val lit)))
    (hread : EnvRead Ω ρ v) :
    ∃ vis transparent π' ρ',
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, lit⟩) π' ∧
      EnvRead Ω ρ' (.lit (some (s, vis)) ⟨transparent, lit⟩) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf.not_live
  obtain ⟨vis, transparent, π', he⟩ := shared_symbolic_singleton_path hview rfl
    (hwf.hctx_self hX) (fun x hx => (Env.hctx_live_mem_iff Γ Ω x).2 (Or.inr hx))
    (by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _)
    (fun h => hwf.allLive_read_hctx h) hinv.closedCycles
    hinv.borrowDepAcyclic hread π
  obtain ⟨ρ', hr⟩ := he.envRead_output hread
  refine ⟨vis, transparent, π', ρ', ?_, hr⟩
  cases hp with
  | base hf hl hp =>
      exact .base hf hl (by
        simpa only [List.append_nil] using
          hp.then ((he.changeCtx_of_ne_deref (fun _ h => by cases h)) :
            PlaceEval (Env.hctx Γ Ω) Ω _ _ _ _ _ _))

theorem access_symbolic_singleton_place {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place} {π : BC.Path}
    {s : SymbolicId} {lit : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ha : BC.Env.PlaceProj Γ Ω.toBC p .immut (.symbolic s (.val lit)) π) :
    ∃ vis transparent π' ρ',
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, lit⟩) π' ∧
      EnvRead Ω ρ' (.lit (some (s, vis)) ⟨transparent, lit⟩) := by
  obtain ⟨v, π', ρ', hp, hv, hr, hl⟩ :=
    access_shared_hctx hinv.core.wellFormedAndLive
      (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hinv.borrowDepAcyclic ha
  exact shared_symbolic_singleton_place hinv hp hv hr

private inductive ConditionalPath (cut source target : PathElems) : Prop where
  | outside : ¬ cut <+: source → target = source → ConditionalPath cut source target
  | inside {Q} : source = cut ++ Q → target = cut ++ (.ifThenElse :: Q) →
      ConditionalPath cut source target

private theorem ConditionalPath.functional {cut source target target' : PathElems}
    (h : ConditionalPath cut source target) (h' : ConditionalPath cut source target') :
    target = target' := by
  cases h with
  | outside hn he =>
      cases h' with
      | outside hn' he' => exact he.trans he'.symm
      | inside hs ht => exact (hn (hs ▸ List.prefix_append cut _)).elim
  | inside hs ht =>
      cases h' with
      | outside hn he => exact (hn (hs ▸ List.prefix_append cut _)).elim
      | inside hs' ht' =>
          have he := List.append_cancel_left (hs.symm.trans hs')
          subst he
          exact ht.trans ht'.symm

private def ConditionalEnvPath (cut source target : Path) : Prop :=
  source.pos = target.pos ∧
    (source.pos = cut.pos → ConditionalPath cut.projs source.projs target.projs) ∧
    (source.pos ≠ cut.pos → source.projs = target.projs)

private theorem ConditionalEnvPath.functional {cut source target target' : Path}
    (h : ConditionalEnvPath cut source target) (h' : ConditionalEnvPath cut source target') :
    target = target' := by
  have hpos := h.1.symm.trans h'.1
  have hprojs : target.projs = target'.projs := by
    by_cases hi : source.pos = cut.pos
    · exact (h.2.1 hi).functional (h'.2.1 hi)
    · exact (h.2.2 hi).symm.trans (h'.2.2 hi)
  cases target
  cases target'
  cases hpos
  cases hprojs
  rfl

private theorem conditional_child {s : SymbolicId} {b : Bool} {v : Value}
    {τ_i_0 τ : BC.Ty} {e : PathElem} {c : Value}
    (h : (Value.ifThenElse s b v τ_i_0 τ).childAt e = some c) :
    e = .ifThenElse ∧ c = v := by
  cases e with
  | deref | loan | bot | var | cycle | field => simp [Value.childAt] at h
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩

private theorem conditional_family_read {α : Type} (F : α → Value)
    {root out current : Value} {P Q : PathElems} {a : α}
    {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
    (hcut : MutRead root P current)
    (hwrite : Write root P (.ifThenElse s b current τ_i_0 τ) out)
    (hf : ∀ {a R out}, (F a).mutableSpineHead = true → R ≠ [] →
      Write (F a) R (.ifThenElse s b current τ_i_0 τ) out → ∃ a', out = F a')
    (hr : Read root Q (F a)) :
    ∃ R a', ConditionalPath P Q R ∧ Read out R (F a') := by
  classical
  by_cases hp : P <+: Q
  · obtain ⟨S, rfl⟩ := hp
    obtain ⟨mid, hleft, hright⟩ := hr.split
    cases hleft.det hcut.toRead
    exact ⟨P ++ (.ifThenElse :: S), a, .inside rfl rfl,
      hwrite.readback.append (.ifThenElse rfl rfl hright)⟩
  · by_cases hq : Q <+: P
    · have hne : Q ≠ P := by rintro rfl; exact hp List.prefix_rfl
      have hh := hcut.ancestor_head hr hq hne
      obtain ⟨S, rfl⟩ := hq
      have hS : S ≠ [] := by rintro rfl; exact hp (by simp)
      obtain ⟨old, middle, hold, hinner, houter⟩ := hwrite.split
      cases hold.det hr
      obtain ⟨a', rfl⟩ := hf hh hS hinner
      exact ⟨Q, a', .outside hp rfl, houter.readback⟩
    · exact ⟨Q, a, .outside hp rfl, (hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hr⟩

private theorem conditional_family_origin {α : Type} (F : α → Value)
    {root out current : Value} {P R : PathElems} {a : α}
    {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
    (hcut : MutRead root P current)
    (hwrite : Write root P (.ifThenElse s b current τ_i_0 τ) out)
    (hf : ∀ {a Q old}, (F a).mutableSpineHead = true → Q ≠ [] →
      Write old Q (.ifThenElse s b current τ_i_0 τ) (F a) → ∃ a', old = F a')
    (hr : Read out R (F a)) :
    (∃ Q a', ConditionalPath P Q R ∧ Read root Q (F a')) ∨
      (R = P ∧ F a = .ifThenElse s b current τ_i_0 τ) := by
  rcases write_read_cases hwrite hr with ⟨hdisj, hold⟩ |
    ⟨S, rfl, hnew⟩ | ⟨S, hp, hS, old, hold, hw⟩
  · exact .inl ⟨R, a, .outside hdisj.1 rfl, hold⟩
  · cases S with
    | nil => exact .inr ⟨by simp, hnew.det (.base rfl rfl)⟩
    | cons e S =>
        obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hnew
        obtain ⟨rfl, rfl⟩ := conditional_child hc
        exact .inl ⟨P ++ S, a, .inside rfl rfl, hcut.toRead.append hi⟩
  · have hnot : ¬ P <+: R := by
      intro he
      have hlen := he.length_le
      rw [hp, List.length_append] at hlen
      exact hS (List.length_eq_zero_iff.mp (by omega))
    have hh := hcut.ancestor_head hold ⟨S, hp.symm⟩
      (fun he => hnot (he ▸ List.prefix_rfl))
    rw [hw.mutableSpineHead_eq hS] at hh
    obtain ⟨a', rfl⟩ := hf hh hS hw
    exact .inl ⟨R, a', .outside hnot rfl, hold⟩

private theorem conditional_env_family_read {α : Type} (F : α → Value)
    {Ω Ω' : Env} {cut π : Path} {root current : Value} {a : α}
    {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
    (hl : Ω.lookup cut.pos = some root) (hc : MutRead root cut.projs current)
    (hw : EnvWrite Ω cut (.ifThenElse s b current τ_i_0 τ) Ω')
    (hf : ∀ {a R out}, (F a).mutableSpineHead = true → R ≠ [] →
      Write (F a) R (.ifThenElse s b current τ_i_0 τ) out → ∃ a', out = F a')
    (hr : EnvRead Ω π (F a)) :
    ∃ ρ a', ConditionalEnvPath cut π ρ ∧ EnvRead Ω' ρ (F a') := by
  cases hw with
  | @base old out hlook hwrite he =>
      cases Option.some.inj (hlook.symm.trans hl)
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : π.pos = cut.pos
          · rw [hi, hl] at hlook'
            cases hlook'
            obtain ⟨Q, a', hQ, hread'⟩ := conditional_family_read F hc hwrite hf hread
            exact ⟨⟨cut.pos, Q⟩, a', ⟨hi, fun _ => hQ, fun hn => (hn hi).elim⟩,
              .base (Env.lookup_update_self hl) hread'⟩
          · refine ⟨π, a, ⟨rfl, fun he => (hi he).elim, fun _ => rfl⟩, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

private theorem conditional_env_family_origin {α : Type} (F : α → Value)
    {Ω Ω' : Env} {cut ρ : Path} {root current : Value} {a : α}
    {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
    (hl : Ω.lookup cut.pos = some root) (hc : MutRead root cut.projs current)
    (hw : EnvWrite Ω cut (.ifThenElse s b current τ_i_0 τ) Ω')
    (hf : ∀ {a Q old}, (F a).mutableSpineHead = true → Q ≠ [] →
      Write old Q (.ifThenElse s b current τ_i_0 τ) (F a) → ∃ a', old = F a')
    (hr : EnvRead Ω' ρ (F a)) :
    (∃ π a', ConditionalEnvPath cut π ρ ∧ EnvRead Ω π (F a')) ∨
      (ρ = cut ∧ F a = .ifThenElse s b current τ_i_0 τ) := by
  cases hw with
  | @base old out hlook hwrite he =>
      cases Option.some.inj (hlook.symm.trans hl)
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : ρ.pos = cut.pos
          · rw [hi, Env.lookup_update_self hl] at hlook'
            cases hlook'
            rcases conditional_family_origin F hc hwrite hf hread with
              ⟨Q, a', hQ, hread'⟩ | ⟨hQ, hv⟩
            · exact .inl ⟨⟨cut.pos, Q⟩, a', ⟨hi.symm, fun _ => hQ, fun hn => (hn rfl).elim⟩,
                .base hl hread'⟩
            · refine .inr ⟨?_, hv⟩
              cases ρ
              cases cut
              cases hi
              cases hQ
              rfl
          · refine .inl ⟨ρ, a, ⟨rfl, fun he => (hi he).elim, fun _ => rfl⟩, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

private theorem write_mutBorrow_target {out new : Value} {P : PathElems}
    {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hw : Write (.mutBorrow ℓ a₀ a p₀ p c) P new out) (hne : P ≠ []) :
    ∃ c', out = .mutBorrow ℓ a₀ a p₀ p c' := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | derefMutBorrow hv hp ho hi =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv | deadShrBorrow hv | deadMutBorrow hv | resLoan hv
  | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | fieldTuple hv
  | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

private theorem write_mutBorrow_source {old new : Value} {P : PathElems}
    {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hw : Write old P new (.mutBorrow ℓ a₀ a p₀ p c)) (hne : P ≠ []) :
    ∃ c', old = .mutBorrow ℓ a₀ a p₀ p c' := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | derefMutBorrow hv hp ho hi =>
      cases ho
      exact ⟨_, hv⟩
  | var hv hp ho | derefBox hv hp ho | pinnedMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho
  | shrLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | resLoan hv hp ho | cyclicResLoan hv hp ho
  | activatedResLoan hv hp ho | activatedResBorrow hv hp ho | fieldTuple hv hg hp ho
  | fieldAdt hv hg hp ho | fieldVariants hv hg hp ho | ifThenElse hv hp ho => cases ho

private theorem write_resLoan_target {out new : Value} {P : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hw : Write (.resLoan res ℓ a₀ a p c vis b₀ b f ts) P new out) (hne : P ≠ []) :
    ∃ c', out = .resLoan res ℓ a₀ a p c' vis b₀ b f ts := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | resLoan hv hp ho hi =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv | deadShrBorrow hv | deadMutBorrow hv
  | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | fieldTuple hv
  | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

private theorem write_resLoan_source {old new : Value} {P : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hw : Write old P new (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) (hne : P ≠ []) :
    ∃ c', old = .resLoan res ℓ a₀ a p c' vis b₀ b f ts := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | resLoan hv hp ho hi =>
      cases ho
      exact ⟨_, hv⟩
  | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho
  | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | cyclicResLoan hv hp ho
  | activatedResLoan hv hp ho | activatedResBorrow hv hp ho | fieldTuple hv hg hp ho
  | fieldAdt hv hg hp ho | fieldVariants hv hg hp ho | ifThenElse hv hp ho => cases ho

/-- The source path is not a strict ancestor of the cut. -/
private def NotAboveCut (cut source : Path) : Prop :=
  ¬ (source.pos = cut.pos ∧ source.projs <+: cut.projs ∧ source.projs ≠ cut.projs)

private theorem ConditionalEnvPath.injective {cut source source' target : Path}
    (h : ConditionalEnvPath cut source target) (h' : ConditionalEnvPath cut source' target) :
    source = source' := by
  have hpos : source.pos = source'.pos := h.1.trans h'.1.symm
  have hprojs : source.projs = source'.projs := by
    by_cases hi : source.pos = cut.pos
    · have hc := h.2.1 hi
      have hc' := h'.2.1 (hpos ▸ hi)
      cases hc with
      | outside hn he =>
          cases hc' with
          | outside hn' he' => exact he.symm.trans he'
          | inside hs ht => exact (hn (by rw [← he, ht]; exact List.prefix_append _ _)).elim
      | inside hs ht =>
          cases hc' with
          | outside hn' he' =>
              exact (hn' (by rw [← he', ht]; exact List.prefix_append _ _)).elim
          | inside hs' ht' =>
              have he := List.append_cancel_left (ht.symm.trans ht')
              cases he
              exact hs.trans hs'.symm
    · exact (h.2.2 hi).trans (h'.2.2 (hpos ▸ hi)).symm
  cases source
  cases source'
  cases hpos
  cases hprojs
  rfl

private theorem ConditionalEnvPath.append {cut source target : Path}
    (h : ConditionalEnvPath cut source target ∧ NotAboveCut cut source) (e : PathElem) :
    ConditionalEnvPath cut (source ++ [e]) (target ++ [e]) ∧
      NotAboveCut cut (source ++ [e]) := by
  obtain ⟨⟨hpos, hin, hout⟩, hna⟩ := h
  refine ⟨⟨by simpa using hpos, fun hi => ?_, fun hi => ?_⟩, fun ⟨hi, hp, hne⟩ => ?_⟩
  · simp only [Path.append_pos, Path.append_projs] at hi ⊢
    cases hin hi with
    | outside hn he =>
        refine .outside (fun hc => ?_) (by rw [he])
        rcases List.prefix_concat_iff.mp hc with hc | hc
        · exact hna ⟨hi, hc ▸ List.prefix_append _ _, by
            intro he'
            have := congrArg List.length hc
            rw [he', List.length_append] at this
            simp at this⟩
        · exact hn hc
    | inside hs ht => exact .inside (by rw [hs, List.append_assoc]) (by rw [ht]; simp)
  · simp only [Path.append_pos, Path.append_projs] at hi ⊢
    rw [hout hi]
  · simp only [Path.append_pos, Path.append_projs] at hi hp hne
    exact hna ⟨hi, (List.prefix_append _ _).trans hp, fun he => by
      rw [he] at hp
      have := hp.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega⟩

private theorem conditional_write_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {cut ρflag : Path} {root current : Value}
    {s : SymbolicId} {b vis transparent : Bool} {τ : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hl : Ω.lookup cut.pos = some root) (hc : MutRead root cut.projs current)
    (hw : EnvWrite Ω cut (.ifThenElse s b current τ τ) Ω')
    (hu : root.UnfoldedPath cut.projs) (hn : PathElem.bot ∉ cut.projs)
    (hflag : EnvRead Ω ρflag (.lit (some (s, vis)) ⟨transparent, .bool b⟩))
    (hcompat : BC.Compat D current.toBC τ)
    (hlive : τ.ValidLifetimes Γ) (hτ : τ.WellFormed D Δ.toBC) :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have forward {π : Path} {r : Value} (hs : r.mutableSpineHead = false)
      (hr : EnvRead Ω π r) :
      ∃ ρ, ConditionalEnvPath cut π ρ ∧ EnvRead Ω' ρ r := by
    obtain ⟨ρ, u, hrel, hr⟩ := conditional_env_family_read (fun () => r) hl hc hw
      (fun hh _ _ => by rw [hs] at hh; cases hh) (a := ()) hr
    exact ⟨ρ, hrel, hr⟩
  have origin {ρ : Path} {r : Value} (hs : r.mutableSpineHead = false)
      (hr : EnvRead Ω' ρ r) :
      (∃ π, ConditionalEnvPath cut π ρ ∧ EnvRead Ω π r) ∨
        (ρ = cut ∧ r = .ifThenElse s b current τ τ) := by
    rcases conditional_env_family_origin (fun () => r) hl hc hw
      (fun hh _ _ => by rw [hs] at hh; cases hh) (a := ()) hr with
      ⟨π, u, hrel, hr⟩ | hn
    · exact .inl ⟨π, hrel, hr⟩
    · exact .inr hn
  have back {ρ : Path} {r : Value} (hs : r.mutableSpineHead = false)
      (hne : r ≠ .ifThenElse s b current τ τ) (hr : EnvRead Ω' ρ r) :
      ∃ π, ConditionalEnvPath cut π ρ ∧ EnvRead Ω π r := by
    rcases origin hs hr with ho | ⟨_, he⟩
    · exact ho
    · exact (hne he).elim
  have forwardMb {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hr : EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c)) :
      ∃ ρ c', ConditionalEnvPath cut π ρ ∧ EnvRead Ω' ρ (.mutBorrow ℓ a₀ a p₀ p c') :=
    conditional_env_family_read (Value.mutBorrow ℓ a₀ a p₀ p) hl hc hw
      (fun _ hn hw => write_mutBorrow_target hw hn) hr
  have backMb {ρ : Path} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hr : EnvRead Ω' ρ (.mutBorrow ℓ a₀ a p₀ p c)) :
      ∃ π c', ConditionalEnvPath cut π ρ ∧ EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c') := by
    rcases conditional_env_family_origin (Value.mutBorrow ℓ a₀ a p₀ p) hl hc hw
      (fun _ hn hw => write_mutBorrow_source hw hn) hr with ho | ⟨_, he⟩
    · exact ho
    · cases he
  have forwardRl {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hr : EnvRead Ω π (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
      ∃ ρ c', ConditionalEnvPath cut π ρ ∧ EnvRead Ω' ρ (.resLoan res ℓ a₀ a p c' vis b₀ b f ts) :=
    conditional_env_family_read (fun c => Value.resLoan res ℓ a₀ a p c vis b₀ b f ts) hl hc hw
      (fun _ hn hw => write_resLoan_target hw hn) hr
  have backRl {ρ : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hr : EnvRead Ω' ρ (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
      ∃ π c', ConditionalEnvPath cut π ρ ∧ EnvRead Ω π (.resLoan res ℓ a₀ a p c' vis b₀ b f ts) := by
    rcases conditional_env_family_origin (fun c => Value.resLoan res ℓ a₀ a p c vis b₀ b f ts)
      hl hc hw (fun _ hn hw => write_resLoan_source hw hn) hr with ho | ⟨_, he⟩
    · exact ho
    · cases he
  have backLoan {ρ : Path} {r : Value} {ℓ : LoanId}
      (hr : EnvRead Ω' ρ r) (hid : r.loanId = some ℓ) :
      ∃ π r₀, ConditionalEnvPath cut π ρ ∧ EnvRead Ω π r₀ ∧ r₀.loanId = some ℓ := by
    rcases Value.loanId_eq_some_iff.mp hid with ⟨vis, a₀, a, f, fs, rfl⟩ |
      ⟨vis, A, a, f, fs, rfl⟩ | ⟨vis, a, c, rfl⟩ |
      ⟨res, a₀, a, p, c, vis, b₀, b, f, fs, rfl⟩ | ⟨vis, A, b₀, b, f, fs, c, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, c₀, he, hr⟩ := backRl hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
  have backBorrow {ρ : Path} {r : Value} {ℓ : LoanId}
      (hr : EnvRead Ω' ρ r) (hid : r.mutBorrowId = some ℓ) :
      ∃ π r₀, ConditionalEnvPath cut π ρ ∧ EnvRead Ω π r₀ ∧ r₀.mutBorrowId = some ℓ := by
    rcases Value.mutBorrowId_eq_some_iff.mp hid with ⟨a₀, a, p₀, p, c, rfl⟩ |
      ⟨A, b, p₀, p, c₀, c, v, rfl⟩ | ⟨res, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ |
      ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ | ⟨a₀, _, p₀, p, c, v, rfl⟩
    · obtain ⟨π, c₀, he, hr⟩ := backMb hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
    · obtain ⟨π, he, hr⟩ := back rfl (by simp) hr; exact ⟨π, _, he, hr, rfl⟩
  have notAbove {π : Path} {r : Value} (hs : r.mutableSpineHead = false)
      (hr : EnvRead Ω π r) : NotAboveCut cut π := by
    rintro ⟨hi, hp, hne⟩
    cases hr with
    | base hlook hread =>
        rw [hi, hl] at hlook
        cases hlook
        have hh := hc.ancestor_head hread hp hne
        rw [hs] at hh
        cases hh
  have forwardR {π : Path} {r : Value} (hs : r.mutableSpineHead = false)
      (hr : EnvRead Ω π r) :
      ∃ ρ, (ConditionalEnvPath cut π ρ ∧ NotAboveCut cut π) ∧ EnvRead Ω' ρ r := by
    obtain ⟨ρ, hrel, hr'⟩ := forward hs hr
    exact ⟨ρ, ⟨hrel, notAbove hs hr⟩, hr'⟩
  have backR {ρ : Path} {r : Value} (hs : r.mutableSpineHead = false)
      (hne : r ≠ .ifThenElse s b current τ τ) (hr : EnvRead Ω' ρ r) :
      ∃ π, (ConditionalEnvPath cut π ρ ∧ NotAboveCut cut π) ∧ EnvRead Ω π r := by
    obtain ⟨π, hrel, hr₀⟩ := back hs hne hr
    exact ⟨π, ⟨hrel, notAbove hs hr₀⟩, hr₀⟩
  have hE : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq hw (EnvRead.base hl hc.toRead) (by simp [Value.folds]))
  have hbindings : ∀ q ∈ Ω'.bindings, Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ q.2 := by
    cases hw with
    | @base old out hlook hwrite he =>
        cases Option.some.inj (hlook.symm.trans hl)
        subst Ω'
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨binder, root'⟩ := q
        change root' = root at he
        subst root'
        have hrw := hwf.bindingsWf (binder, root) (List.mem_of_getElem? hq)
        have hcw := hrw.mutRead hc
        have hnew : (Value.ifThenElse s b current τ τ).WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
          ⟨hcw, hτ, hcompat, .refl, hτ⟩
        have hshape : (Value.ifThenElse s b current τ τ).toBC.shape = current.toBC.shape := by
          cases b with
          | false =>
              simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.shape] using hcompat.toShape.symm
          | true => simp only [Value.toBC, ↓reduceIte, BC.Ty.shape]
        exact update_forall (P := fun v => Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ v) hq hwf.bindingsWf
          (hrw.write_pres hwrite hc hnew hshape hn hu hwf.declsWf)
  have hhid := EnvWrite.hidden_eq hw (EnvRead.base hl hc.toRead) (by simp only [Value.hidden])
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := by rw [hE]; exact hbindings
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := ?_
    crbToCrlH := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_
    allLive := ?_ }
  · rw [hE]
    intro π vis ℓ a₀ a f fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', b₀, b, p₀, p, c, hr', hrel⟩ := hwf.mlToMbH hr₀
    rcases hr' with hr' | ⟨τ_c, hr'⟩
    · obtain ⟨ρ, c', _, hr''⟩ := forwardMb hr'
      exact ⟨ρ, b₀, b, p₀, p, c', Or.inl hr'', hrel⟩
    · obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
      exact ⟨ρ, b₀, b, p₀, p, c, Or.inr ⟨τ_c, hr''⟩, hrel⟩
  · rw [hE]
    intro π ℓ a₀ a p₀ p c hr
    obtain ⟨π₀, c₀, _, hr₀⟩ := backMb hr
    obtain ⟨π', vis, b₀, b, f, fs, hr', hrel⟩ := hwf.mbToMlH hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, vis, b₀, b, f, fs, hr'', hrel⟩
  · rw [hE]
    intro π vis ℓ A a f fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', b, p₀, p, c₀, c, v, hr', hty⟩ := hwf.cmlToCmbH hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, b, p₀, p, c₀, c, v, hr'', hty⟩
  · rw [hE]
    intro π ℓ A b p₀ p c₀ c v hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', vis, a, f, fs, hr', hty⟩ := hwf.cmbToCmlH hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, vis, a, f, fs, hr'', hty⟩
  · rw [hE]
    intro π res vis ℓ a₀ b₀ b a p f fs c hr
    obtain ⟨π₀, c₀, _, hr₀⟩ := backRl hr
    obtain ⟨π', res', a', b', p', f₀', f', fs', hr', hp, hf⟩ := hwf.rlToRbH hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, res', a', b', p', f₀', f', fs', hr'', hp, hf⟩
  · rw [hE]
    intro π res ℓ a₀ a b₀ b p f₀ f fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', res', vis, a', b', p', f', fs', c, hr', hp, hf⟩ := hwf.rbToRlH hr₀
    obtain ⟨ρ, c', _, hr''⟩ := forwardRl hr'
    exact ⟨ρ, res', vis, a', b', p', f', fs', c', hr'', hp, hf⟩
  · rw [hE]
    intro π vis ℓ A b₀ b f fs c hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', b', f₀', f', p, fs', hr', hty, hf⟩ := hwf.crlToCrbH hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, b', f₀', f', p, fs', hr'', hty, hf⟩
  · rw [hE]
    intro π ℓ A b₀ b f₀ f p fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', vis, b', f', fs', c, hr', hty, hf⟩ := hwf.crbToCrlH hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, vis, b', f', fs', c, hr'', hty, hf⟩
  · intro π π' ℓ v v' hr hr' hi hi'
    obtain ⟨π₀, v₀, hrel₀, hr₀, hi₀⟩ := backLoan hr hi
    obtain ⟨π₁, v₁, hrel₁, hr₁, hi₁⟩ := backLoan hr' hi'
    have he := hwf.loanUnique hr₀ hr₁ hi₀ hi₁
    subst π₁
    exact (hrel₀.functional hrel₁).symm
  · intro π π' ℓ v v' hr hr' hi hi'
    obtain ⟨π₀, v₀, hrel₀, hr₀, hi₀⟩ := backBorrow hr hi
    obtain ⟨π₁, v₁, hrel₁, hr₁, hi₁⟩ := backBorrow hr' hi'
    have he := hwf.borrowUnique hr₀ hr₁ hi₀ hi₁
    subst π₁
    exact (hrel₀.functional hrel₁).symm
  · rw [hE]
    intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π_l, vis, β, v_l, hr', hle, hsub⟩ := hwf.sbToSlH hr₀
    obtain ⟨ρ_l, _, hr_l⟩ := forward rfl hr'
    exact ⟨ρ_l, vis, β, v_l, hr_l, hle, hsub⟩
  · intro π π' t lit lit' vis vis' hr hr'
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π₁, _, hr₁⟩ := back rfl (by simp) hr'
    exact hwf.symbolicAgreement hr₀ hr₁
  · intro π π' t lit vis bit v τ₀ τ hr hr'
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    rcases origin rfl hr' with ⟨π₁, _, hr₁⟩ | ⟨_, he⟩
    · exact hwf.symbolicConditionalAgreement hr₀ hr₁
    · cases he
      have he := hwf.symbolicAgreement hr₀ hflag
      rw [he]
  · intro π π' t bit bit' v v' τ₀ τ τ₀' τ' hr hr'
    rcases origin rfl hr with ⟨π₀, _, hr₀⟩ | ⟨_, he⟩
    · rcases origin rfl hr' with ⟨π₁, _, hr₁⟩ | ⟨_, he'⟩
      · exact hwf.conditionalAgreement hr₀ hr₁
      · cases he'
        exact (BC.Literal.Val.bool.inj (hwf.symbolicConditionalAgreement hflag hr₀)).symm
    · cases he
      rcases origin rfl hr' with ⟨π₁, _, hr₁⟩ | ⟨_, he'⟩
      · exact BC.Literal.Val.bool.inj (hwf.symbolicConditionalAgreement hflag hr₁)
      · cases he'
        rfl
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    cases hw with
    | @base old out hlook hwrite he =>
        cases Option.some.inj (hlook.symm.trans hl)
        subst Ω'
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨binder, root'⟩ := q
        change root' = root at he
        subst root'
        have hv := hwf.allLive_of_envRead (EnvRead.base hl hc.toRead)
        have hliveE : τ.ValidLifetimes (Γ.extend Ω.hidden []) :=
          BC.Ty.ValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) hlive
        exact update_forall (P := Value.AllValidLifetimes (Γ.extend Ω.hidden [])) hq
          (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive r hr))
          ((Value.AllValidLifetimes.hctx_iff.mp
            (hwf.allLive (binder, root) (List.mem_of_getElem? hq))).write hwrite ⟨hv, hliveE, hliveE⟩)

/-- Wrapping a mutable place in a conditional value preserves the self-referential
    invariants `hidden_pinned`, `pinned_links` and `frozen_kill_steps`. -/
theorem Env.selfrefFields_conditionalWrite {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {cut : Path} {v : Value}
    {s : SymbolicId} {b : Bool} {τ : BC.Ty}
    (hr : EnvRead Ω cut v) (hw : EnvWrite Ω cut (.ifThenElse s b v τ τ) Ω')
    (hvis : Ω.VisiblePath cut) {h : Nat}
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    Ω'.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω' ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω' := by
  refine Env.selfrefFields_wrap (e₀ := .ifThenElse) hr hw ?_ rfl (fun he => by cases he)
    (fun he => by cases he) rfl (Or.inl hvis)
    (fun a ha => Or.inl (by simpa [Value.initLfts] using ha)) hsel
  intro e c
  cases e with
  | ifThenElse => simp [Value.childAt, eq_comm]
  | deref | loan | bot | var | cycle | field => simp [Value.childAt]

theorem conditional_write_preserves {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place} {cut ρflag : Path} {v : Value}
    {s : SymbolicId} {b vis transparent : Bool} {τ : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut v cut)
    (hu : Ω.UnfoldedPath cut) (hm : Ω.MutablePath cut v)
    (hn : PathElem.bot ∉ cut.projs)
    (hflag : EnvRead Ω ρflag (.lit (some (s, vis)) ⟨transparent, .bool b⟩))
    (hcompat : BC.Compat D v.toBC τ)
    (hlive : τ.ValidLifetimes Γ) (hτ : τ.WellFormed D Δ.toBC)
    (hτUp : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) → β ∉ τ.lifetimes)
    (hw : EnvWrite Ω cut (.ifThenElse s b v τ τ) Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hr : EnvRead Ω cut v := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  have hwf : Env.WellFormedAndLive D Δ Γ Ω' := by
    cases hr with
    | base hl hi =>
        exact conditional_write_wellFormed hinv.core.wellFormedAndLive hl (hm _ hl)
          hw (hu _ hl) hn hflag hcompat hlive hτ
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hhw' : Env.HiddenWf Γ Ω' := by
    have hτΓ : ∀ a ∈ τ.lifetimes, a ∈ Γ.lifetimes := fun a ha =>
      BC.LftCtx.live_sub_lifetimes Γ _ (BC.Ty.lifetimes_allLive hlive a ha)
    have h := hhw.writePlace_selfref (w := .lit none ⟨false, .bool b⟩) hr
      (hp.cycleFreePath hinv.closedCycles) hn hw
      (by simp only [Value.hidden, List.append_nil, List.Perm.refl])
      (fun h => ⟨h, trivial⟩)
      (fun a ha => by
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.lifetimes,
              Finset.mem_union] at ha
            rcases ha with ha | ha
            · exact Or.inl (hτΓ a ha)
            · exact Or.inr ha
        | true =>
            simp only [Value.toBC, ↓reduceIte, BC.Ty.lifetimes, Finset.mem_union] at ha
            rcases ha with ha | ha
            · exact Or.inr ha
            · exact Or.inl (hτΓ a ha))
    exact Env.HiddenWf.tail_consAnon h rfl
  have hsel := Env.selfrefFields_conditionalWrite (D := D) (Δ := Δ) (Γ := Γ) hr hw
    (Env.visiblePath_of_mutable (hp.findVarPos_of_closed hinv.closedCycles) hm hu hn)
    (by simpa [Env.consAnonList] using
      (⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps⟩ :
        (Env.consAnonList [] Ω).HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Env.consAnonList [] Ω) ∧
          Env.FrozenKillStepsHeld D Δ Γ 0 (Env.consAnonList [] Ω)))
  have hE : Env.hctx Γ (Env.consAnonList [] Ω') = Env.hctx Γ (Env.consAnonList [] Ω) :=
    id (by
      simpa only [Env.consAnonList_nil] using EnvWrite.hctx_eq (Γ := Γ) hw hr (by simp [Value.folds]))
  have hvf' : Env.VarPayloadsFrozen Γ (Env.consAnonList [] Ω') := by
    have hvf : Env.VarPayloadsFrozen Γ Ω := by simpa [Env.consAnonList] using hinv.varFrozen
    have hr' := hr
    rcases hr' with ⟨hl, -⟩
    simpa [Env.consAnonList] using hvf.write hw (hm _ hl).var_not_mem fun w hw' =>
      hvf.read hr w (by simpa [Call.varPayloads] using hw')
  -- the invariant kit of the target
  have hL72 : Env.HiddenPinned2 Γ Ω' :=
    (show Env.HiddenPinned2 Γ Ω from hinv.hiddenPinned2.real).wrap
      (E := .ifThenElse) hr hw (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
      (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h) (fun a => by rw [hhid])
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]))
  have hL72V : Env.CurHiddenPinned2V Γ Ω' :=
    (show Env.CurHiddenPinned2V Γ Ω by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).wrap
      (E := .ifThenElse) hr hw (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
      (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h) (fun a => by rw [hhid])
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]))
  have hk₀ : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hk : Env.SimKitB D Δ Γ Ω' := by
    refine ⟨hk₀.pmbAnchorsHidden.addIfThenElse hr hw,
      Env.PhiFoldExists.envWrite hk₀.phiFoldExists hw
        (Value.PhiOk.phiFoldExists (show Value.PhiOk (.ifThenElse s b v τ τ) from
          (Env.PhiFoldExists.envRead hk₀.phiFoldExists hr).phiOk))⟩
  /- The stored E2 conjuncts: the conditional wraps the place's value in place (visible along
     `.ifThenElse`), so every subject is the source's (`Env.e2Corr_wrapPlace_w2`). -/
  have hkh : Env.SimKitH D Δ Γ [] Ω' := by
    have hAw := hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])
    have hHw : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    have hfind := hp.findVarPos_of_closed hinv.closedCycles
    obtain ⟨xr, rr, hgetr, hvr⟩ := Env.visiblePath_of_mutable hfind hm hu hn
    have hl : Ω.lookup cut.pos = some rr := by simp [Env.lookup, hgetr]
    have hrv : Read rr cut.projs v := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hcorr : Env.E2Corr_w2 Ω' Ω := by
      cases hw with
      | @base root₀ root' hlook hwrite hΩ =>
          subst hΩ
          have hroot : root₀ = rr := Option.some.inj (hlook.symm.trans hl)
          subst hroot
          exact Env.e2Corr_wrapPlace_w2 hgetr (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
            hvr hrv (e₀ := .ifThenElse) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩
            (fun _ _ _ _ _ h => by cases h) (Env.chain_congr_perm hHw hAw)
    have hupEq : Ω'.upConstraints = Ω.upConstraints := by
      cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _
    exact Env.SimKitH.of_relocate (held := []) (held' := []) hinv.deadFormsOuter hk hHw hAw hcorr
      hupEq
  /- TU and the kill-step kit: the write is in the current frame and keeps the hidden lifetimes
     and the anchor pairs. -/
  have hupEq : Ω'.upConstraints = Ω.upConstraints := by
    cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _
  have hoF : Ω'.outFrames = Ω.outFrames := EnvWrite.outFrames_of_lt_kst hw
    (Env.lt_curFrame_length_of_findVarPos (hp.findVarPos_of_closed hinv.closedCycles))
  have hks : Env.SimKitKS D Δ Γ [] Ω' :=
    Env.SimKitKS.of_outFramesB hinv (congrArg Env.bindings hoF)
      (fun a => by simp only [Env.consAnonList_nil, hhid])
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])) hupEq
  /- The stored landing clauses (round m98I, LL-HS/EC): the conditional is inserted in the current
     frame; the frames below are untouched, hidden lifetimes and anchor pairs kept. -/
  obtain ⟨hloC, hploC⟩ := hinv.outerShift_m98I (held' := []) (Ω' := Ω')
    (Env.shift_of_outFrames_m98I (congrArg Env.bindings hoF))
    (fun a => by simp only [Env.consAnonList_nil, hhid])
    (fun q hq => (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]) q).mpr hq)
  /- F‴ₕ (round m208A): the conditional wraps the place's value in place
     (`Env.fksCorr_envWritePlace_m208A`). -/
  have hfvaC : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω') := by
    have hAw := hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])
    have hHw : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    rw [Env.consAnonList_nil]
    exact (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot).of_corr_m208A
      (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned) hhw hHw hAw
      (Env.fksCorr_envWritePlace_m208A hw
        (Env.visiblePath_of_mutable (hp.findVarPos_of_closed hinv.closedCycles) hm hu hn)
        (.inl ⟨v, .ifThenElse, ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩,
          hr, fun _ _ _ _ _ _ h => by cases h⟩)
        (Env.chain_congr_perm hHw hAw)) hupEq
  have hup' : Env.UpWf Γ (Env.consAnonList [] Ω') := by
    rw [Env.consAnonList_nil]
    have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.upWf
    have hAw := hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])
    refine hup₀.envWrite hw
      (fun c hc => hhid.symm ▸ List.mem_toFinset.mp (hup₀.1 c hc).1)
      (fun p hp => (hAw p).mp hp)
      fun x root' hmem c hc β hle hβ => ?_
    cases hw with
    | @base root₀ root₁ hlook hwrite hΩ =>
        subst hΩ
        obtain ⟨⟨b₀, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hlook
        simp only at hr₀
        subst hr₀
        rw [Env.bindings_update _ _ _ hget] at hmem
        rcases List.mem_or_eq_of_mem_set hmem with hmem₀ | heq
        · exact hup₀.2.1 c hc β hle x root' hmem₀ hβ
        · injection heq with hb' hv'
          subst hb' hv'
          rcases Finset.mem_union.mp (hwrite.toBC_lifetimes_subset hβ) with h1 | h2
          · exact hup₀.2.1 c hc β hle x r₀ (List.mem_of_getElem? hget) h1
          · have hsub : (Value.ifThenElse s b v τ τ).toBC.lifetimes ⊆
                v.toBC.lifetimes ∪ τ.lifetimes := by
              intro a ha
              cases b with
              | false =>
                  simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.lifetimes,
                    Finset.mem_union] at ha ⊢
                  exact ha.symm
              | true =>
                  simpa only [Value.toBC, ↓reduceIte, BC.Ty.lifetimes] using ha
            rcases Finset.mem_union.mp (hsub h2) with hvβ | hτβ
            · have hvread : Read r₀ cut.projs v := by
                cases hr with
                | base hl' hr' =>
                    rw [hlook] at hl'
                    cases hl'
                    exact hr'
              obtain ⟨x', r', hget', hva'⟩ := Env.visiblePath_of_mutable
                (hp.findVarPos_of_closed hinv.closedCycles) hm hu hn
              rw [hget] at hget'
              injection hget' with heq'
              injection heq' with _ hr'
              subst hr'
              exact hup₀.2.1 c hc β hle x r₀ (List.mem_of_getElem? hget)
                (Read.toBC_lifetimes_subset hvread hva' hvβ)
            · exact hτUp c hc β hle hτβ
  refine Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := hvf') (hk := hk) (hkh := hkh)
    (hhh := Env.HeldHiddenWf.nil _) (hks := hks) (hlo := hloC) (hplo := hploC) (hfva := hfvaC)
    /- round m248B: `outer_unexposed` (the conditional is inserted in the current frame) -/
    (hou := hinv.outerUnexposed.of_outFrames_anchors_m244B hoF subset_rfl subset_rfl
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])))
    /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
    (hnf := hinv.outerNFSyn_outFramesB_m354A (congrArg Env.bindings hoF) (fun a => by simp only [Env.consAnonList_nil, hhid]) (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])))
    /- round m418B: `rb_hidden_eq` (the conditional wraps the place's value in place) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact hinv.rbNil_m418B.envWrite hw (hinv.rbNil_m418B.envRead hr).ite fun a ha => by
        rwa [hhid] at ha)
    (hpin2V := by simpa only [Env.consAnonList_nil] using hL72V)
    (hmb := hinv.outerMbSyn_outFramesB_m367B (congrArg Env.bindings hoF) (fun a => by simp only [Env.consAnonList_nil, hhid]) (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]))) ?_
  refine ⟨⟨hwf, fun hm hb => by
      rw [hE]
      exact Env.AnonDroppable.write_place hinv.core.anonDroppable hp hinv.closedCycles hw hm hb,
    (Env.OuterFramesFrozen.write_place hinv.core.outerFrozen.stored hp hinv.closedCycles
      hw).toOuterFrozen (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))), (Env.OuterAnchAtP_m160A.write_place hinv.core.outerAnch.stored hp hinv.closedCycles
      hw).toStored (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hw hr (by simp [Value.folds])))⟩,
    ?_, ?_,
    by simpa [Env.consAnonList] using hhw', hsel.1, hsel.2.1,
    by simpa [Env.consAnonList] using hsel.2.2,
    by
      rw [Env.consAnonList_nil]
      exact (show Env.OuterRevealedCovered D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered).of_outFrames_hctx
        (fun q hq => by rwa [Env.outFrames_write_place hp hinv.closedCycles hw] at hq)
        (fun a => by rw [hhid])
        (id (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))),
    Env.AnchorsContained.envWrite (Ω' := Ω') (show Env.AnchorsContained Γ Ω from hinv.anchorsContained) hw hr
      (fun a => by rw [hhid]) (List.Subperm.refl _)
      ((hr.anchorsContained (show Env.AnchorsContained Γ Ω from
        hinv.anchorsContained)) : v.AnchorsContained _) (fun _ h => h),
        Env.HiddenPinned2W.ofReal hL72,
        Env.AnchorsAcyclicW.ofReal (show Env.AnchorsAcyclic Ω' from
          (show Env.AnchorsAcyclic Ω from hinv.anchorsAcyclic.real).of_subset fun q hq =>
            (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]) q).mp hq),
          Env.FrozenKillSteps2W.ofReal
            ((show Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω from hinv.fks2).wrap
              (e₀ := .ifThenElse) hr hw (fun e c => by
                cases e with
                | ifThenElse => simp [Value.childAt, eq_comm]
                | deref | loan | bot | var | cycle | field => simp [Value.childAt]) rfl (fun he => by cases he) rfl
              (Or.inl (Env.visiblePath_of_mutable (hp.findVarPos_of_closed hinv.closedCycles)
                hm hu hn))),
          hup'⟩
  · exact hinv.closedCycles.envWrite hw (.ifThenElse (hp.closedCycles hinv.closedCycles))
      (hp.cycleFreePath hinv.closedCycles)
  · have hbound : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Env.borrowBound_self Ω
    have hnew : (Value.ifThenElse s b v τ τ).BorrowBound (fun a b => BorrowDep Ω a b 0) := by
      simpa only [Value.BorrowBound] using Env.BorrowBound.read hbound hr
    have hzero : ∀ ℓ, v.ZeroBound (fun a b => BorrowDep Ω a b 0) ℓ →
        (Value.ifThenElse s b v τ τ).ZeroBound (fun a b => BorrowDep Ω a b 0) ℓ := by
      intro ℓ hz
      simpa only [Value.ZeroBound, Value.zeroLoans] using hz
    intro ℓ n hd
    exact Env.BorrowBound.acyclic_of_origin (Env.BorrowBound.write hbound hw hr hzero hnew)
      hinv.borrowDepAcyclic hd

theorem addIfThenElse_sim_of_permutation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolicId} {τ τ' : BC.Ty}
    (η : Equiv.Perm SymbolicId) (b : Bool)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hflag : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .immut (.symbolic s (.val (.bool b))) π)
    (hplace : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p' .mut τ π')
    (hcompat : BC.Compat D τ τ') (hlive : τ'.ValidLifetimes Γ)
    (hwf : τ'.WellFormed D Δ.toBC)
    (hτUp : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) → β ∉ τ'.lifetimes)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds η) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω_r') :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω_r' := by
  have hg := hflag.substSymbolicIds η.symm
  have ha := hplace.substSymbolicIds η.symm
  have hw := hwrite.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hg ha hw
  simp only [BC.Ty.substSymbolicIds] at hg
  obtain ⟨vis, transparent, πflag, ρflag, hpflag, hrflag⟩ := access_symbolic_singleton_place hinv hg
  obtain ⟨i, Pi⟩ := π'
  obtain ⟨v, j, hp, hto, hl, hu, hm⟩ :=
    access_toBC_mut_supported (Ω := Ω) hinv.core.wellFormedAndLive
      (by simpa [Env.consAnonList] using hinv.hiddenWf) hinv.closedCycles ha
  have hcompat₀ : BC.Compat D v.toBC (τ'.substSymbolicIds η.symm) := by
    rw [hto]
    exact hcompat.substSymbolicIdsRec
      (access_toBCWithSymbolicIds_wellFormed η hinv.core.wellFormedAndLive hplace) hwf.toL
      (BC.Ty.ClosedIn.toLCv (access_toBCWithSymbolicIds_closed η hinv.core.wellFormedAndLive hplace))
      (BC.Ty.ClosedIn.toLCv hwf.closed) η.symm
  have hlive₀ := (allValidLifetimes_substSymbolicIds η.symm Γ τ').mpr hlive
  have hwf₀ := hwf.substSymbolicIds η.symm
  obtain ⟨Ω', hwrite₀⟩ :=
    writeExists_of_place hp
      (.ifThenElse (η.symm s) b v (τ'.substSymbolicIds η.symm) (τ'.substSymbolicIds η.symm))
  have hi := conditional_write_preserves hinv hp hu hm
    (BC.PathElems.bot_not_mem_toLLBCA Pi) hrflag hcompat₀ hlive₀ hwf₀
    (fun c hc β hle hβ => hτUp c hc β hle (by rwa [BC.Ty.lifetimes_substSymbolicIds] at hβ))
    hwrite₀
  have hnew : (Value.ifThenElse (η.symm s) b v (τ'.substSymbolicIds η.symm)
      (τ'.substSymbolicIds η.symm)).toBC =
      (if b then BC.Ty.ifThenElse s τ τ' else .ifThenElse s τ' τ).substSymbolicIds η.symm := by
    cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.substSymbolicIds, hto]
    | true => simp only [Value.toBC, ↓reduceIte, BC.Ty.substSymbolicIds, hto]
  have he := envWrite_toBC hp ha hwrite₀ hw hnew hinv.closedCycles hm hu
  refine ⟨Ω', ?_, hi,
    (congrArg (BC.Env.substSymbolicIds η) he).trans (env_substSymbolicIds_perm_symm ..)⟩
  cases b with
  | false => exact .single (.addIfThenElseFalse hpflag hp hcompat₀ hlive₀ hwf₀ hwrite₀ rfl)
  | true => exact .single (.addIfThenElseTrue hpflag hp hcompat₀ hlive₀ hwf₀ hwrite₀ rfl)

theorem addIfThenElse_simWithSymbolicIds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolicId} {τ τ' : BC.Ty}
    (hinjective : Function.Injective σ) (b : Bool)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hflag : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .immut (.symbolic s (.val (.bool b))) π)
    (hplace : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p' .mut τ π')
    (hcompat : BC.Compat D τ τ') (hlive : τ'.ValidLifetimes Γ)
    (hwf : τ'.WellFormed D Δ.toBC)
    (hτUp : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) → β ∉ τ'.lifetimes)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds σ) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω_r') :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
  rw [← hinput] at hflag hplace hwrite
  obtain ⟨Ω', hr, hi, he⟩ :=
    addIfThenElse_sim_of_permutation η b hinv hflag hplace hcompat hlive hwf hτUp hwrite
  exact ⟨Ω', hr, hi, η, η.injective, he⟩

/-- Same as `addIfThenElse_simWithSymbolicIds`, also exposing that `upConstraints`, `hidden`,
    and `anchors` are unchanged. -/
theorem addIfThenElse_simWithSymbolicIds_up {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolicId} {τ τ' : BC.Ty}
    (hinjective : Function.Injective σ) (b : Bool)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hflag : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .immut (.symbolic s (.val (.bool b))) π)
    (hplace : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p' .mut τ π')
    (hcompat : BC.Compat D τ τ') (hlive : τ'.ValidLifetimes Γ)
    (hwf : τ'.WellFormed D Δ.toBC)
    (hτUp : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) → β ∉ τ'.lifetimes)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds σ) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω_r') :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ x ∈ Ω'.hidden, x ∈ Ω.hidden) ∧ (∀ q ∈ Ω'.anchors, q ∈ Ω.anchors) ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
  rw [← hinput] at hflag hplace hwrite
  have hg := hflag.substSymbolicIds η.symm
  have ha := hplace.substSymbolicIds η.symm
  have hw := hwrite.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hg ha hw
  simp only [BC.Ty.substSymbolicIds] at hg
  obtain ⟨vis, transparent, πflag, ρflag, hpflag, hrflag⟩ := access_symbolic_singleton_place hinv hg
  obtain ⟨i, Pi⟩ := π'
  obtain ⟨v, j, hp, hto, hl, hu, hm⟩ :=
    access_toBC_mut_supported (Ω := Ω) hinv.core.wellFormedAndLive
      (by simpa [Env.consAnonList] using hinv.hiddenWf) hinv.closedCycles ha
  have hcompat₀ : BC.Compat D v.toBC (τ'.substSymbolicIds η.symm) := by
    rw [hto]
    exact hcompat.substSymbolicIdsRec
      (access_toBCWithSymbolicIds_wellFormed η hinv.core.wellFormedAndLive hplace) hwf.toL
      (BC.Ty.ClosedIn.toLCv (access_toBCWithSymbolicIds_closed η hinv.core.wellFormedAndLive hplace))
      (BC.Ty.ClosedIn.toLCv hwf.closed) η.symm
  have hlive₀ := (allValidLifetimes_substSymbolicIds η.symm Γ τ').mpr hlive
  have hwf₀ := hwf.substSymbolicIds η.symm
  obtain ⟨Ω', hwrite₀⟩ :=
    writeExists_of_place hp
      (.ifThenElse (η.symm s) b v (τ'.substSymbolicIds η.symm) (τ'.substSymbolicIds η.symm))
  have hi := conditional_write_preserves hinv hp hu hm
    (BC.PathElems.bot_not_mem_toLLBCA Pi) hrflag hcompat₀ hlive₀ hwf₀
    (fun c hc β hle hβ => hτUp c hc β hle (by rwa [BC.Ty.lifetimes_substSymbolicIds] at hβ))
    hwrite₀
  have hnew : (Value.ifThenElse (η.symm s) b v (τ'.substSymbolicIds η.symm)
      (τ'.substSymbolicIds η.symm)).toBC =
      (if b then BC.Ty.ifThenElse s τ τ' else .ifThenElse s τ' τ).substSymbolicIds η.symm := by
    cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.substSymbolicIds, hto]
    | true => simp only [Value.toBC, ↓reduceIte, BC.Ty.substSymbolicIds, hto]
  have he := envWrite_toBC hp ha hwrite₀ hw hnew hinv.closedCycles hm hu
  have hr : EnvRead Ω ⟨j, Pi.toLLBCA⟩ v := by
    cases hp with
    | base _ hlk hi' => exact placeEval_mut_envRead (.base hlk (.base rfl rfl)) hi' rfl
  have hupEq : Ω'.upConstraints = Ω.upConstraints := by
    cases hwrite₀ with | base _ _ h => subst h; exact Env.upConstraints_update ..
  have hhid : ∀ x ∈ Ω'.hidden, x ∈ Ω.hidden := fun x hx => by
    have hp' := hwrite₀.hidden_perm hr
    simp only [Value.hidden] at hp'
    exact ((List.perm_append_right_iff v.hidden).mp hp').mem_iff.mp hx
  have hanc : ∀ q ∈ Ω'.anchors, q ∈ Ω.anchors := fun q hq =>
    (hwrite₀.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]) q).mp hq
  refine ⟨Ω', ?_, hi, hupEq, hhid, hanc, η, η.injective,
    (congrArg (BC.Env.substSymbolicIds η) he).trans (env_substSymbolicIds_perm_symm ..)⟩
  cases b with
  | false => exact .single (.addIfThenElseFalse hpflag hp hcompat₀ hlive₀ hwf₀ hwrite₀ rfl)
  | true => exact .single (.addIfThenElseTrue hpflag hp hcompat₀ hlive₀ hwf₀ hwrite₀ rfl)

end BorrowCheck.LLBCA
