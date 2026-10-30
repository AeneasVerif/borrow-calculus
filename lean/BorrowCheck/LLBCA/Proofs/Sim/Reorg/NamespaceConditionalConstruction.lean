module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.NestedReadRelocation
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWriteWalk

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private def scalarSingleton (lit : BC.Literal.Val) : BC.Value → Prop
  | .lit l | .symbolic _ l => l = .val lit
  | .mutLoan _ v | .shrLoan _ v => scalarSingleton lit v
  | .resLoan _ _ _ _ f => scalarSingleton lit f
  | .ifThenElse _ t f => scalarSingleton lit t ∧ scalarSingleton lit f
  | _ => False

private theorem scalarSingleton_backward {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {v w : BC.Value} (h : BC.SharedSubtype D Δ Γ v w)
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
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Value.eq_fnPtr_of_mapOptLifetimes ht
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
  | mutLoanSame hs ht hi ih
  | mutLoanRight hs ht hi _ ih =>
      subst hs; subst ht
      exact ih hw
  | bot hs ht _ _ =>
      subst ht
      cases hw
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact hw
  | resLoan hs ht ha hb hp hi hf _ _ ihf =>
      subst hs; subst ht
      exact ihf hw

private theorem SharedSubtypeVT.literal_singleton {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {lv : Literal} {lit : BC.Literal.Val}
    (h : SharedSubtypeVT D Δ Γ m (.lit none lv) (.lit (.val lit))) :
    lv.lit = lit := by
  generalize hv₀ : Value.lit none lv = v at h
  generalize ht₀ : BC.Value.lit (.val lit) = τ at h
  induction h with
  | lit hs ht hi =>
      subst hv₀ ht₀
      cases hs
      cases ht
      rcases BC.ExtSubtype.literal_view hi with h | h
      · cases h
        rfl
      · rename_i l
        cases l with
        | bool b => cases h
        | int τ n => cases h
  | var hs | mutBorrow hs | mutBorrowExists hs | cyclicMutBorrow hs | cyclicMutBorrowExists hs
  | deadMutBorrow hs | deadMutBorrowExists hs | shrBorrow hs | deadShrBorrow hs
  | mutLoan hs | mutLoanExists hs | virtualMutLoan hs | virtualMutLoanExists hs
  | cyclicMutLoan hs | fakeMutLoan hs | fakeMutLoanExists hs
  | virtualMutLoanSkip hs | fakeMutLoanSkip hs | shrLoan hs | resBorrow hs | resBorrowExists hs
  | cyclicResBorrow hs | cyclicResBorrowExists hs | activatedResBorrow hs
  | activatedResBorrowSkip hs | resLoan hs | resLoanExists hs | cyclicResLoan hs
  | cyclicResLoanExists hs | activatedResLoan hs | activatedResLoanSkip hs
  | box hs | tuple hs | botBot hs | botEnter hs | shrLoanLeft hs
  | adt hs | adtView hs | cons hs | ifThenElseTrue hs | ifThenElseFalse hs | fnPtr hs | ghost hs =>
      subst hv₀
      cases hs
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a literal or symbolic type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the head inversion of that chain at a literal or
         symbolic type (loans above it), with mode liveness (`ExtModeLive`). -/
      sorry
  | resBorrowRight ht | resLoanDeadRight ht | bot ht | mutLoanRight ht
  | shrLoanRight ht =>
      subst ht₀
      cases ht
  | symbolicElim hs | symbolicSubtype hs =>
      subst hv₀
      cases hs
  | lower _ _ _ ih => exact ih hv₀ ht₀

private theorem shared_symbolic_singleton_path {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path} {v : Value} {τ : BC.Value}
    {s : SymbolId} {lit : BC.Literal.Val} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m)
    (hview : SharedSubtypeVT D Δ Γ m v τ)
    (heq : τ = .symbolic s (.val lit))
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Ω.ClosedCycles) (hacyc : Ω.BorrowDepAcyclic)
    (hread : EnvRead Ω ρ v) :
    ∀ π, ∃ vis transparent π', PlaceEval Γ Ω π v [] .immut
      (.lit (some (s, vis)) ⟨transparent, lit⟩) π' := by
  induction hview generalizing s lit ρ with
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a literal or symbolic type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the head inversion of that chain at a literal or
         symbolic type (loans above it), with mode liveness (`ExtModeLive`). -/
      sorry
  | lit hs ht hi | var hs ht hc | mutBorrow hs ht hl hc hi ih
  | mutBorrowExists hs ht | cyclicMutBorrowExists hs ht | deadMutBorrowExists hs ht
  | fakeMutLoanExists hs ht | cyclicResBorrowExists hs ht | adtView hs ht
  | cyclicMutBorrow hs ht hl hc hi | deadMutBorrow hs ht hl hc hi
  | shrBorrow hs ht hl hi | deadShrBorrow hs ht hl hi
  | fakeMutLoan hs ht hl hi ih | shrLoan hs ht hi ih
  | cyclicResBorrow hs ht hl hm hc hi | activatedResBorrow hs ht hi ih
  | resBorrowRight ht hi ih | activatedResLoan hs ht hd hc hi hj ih
  | resLoanDeadRight ht hd hc hi hj ih | box hs ht hi ih | tuple hs ht hn hi ih
  | botBot hs ht hc | bot ht hc | mutLoanRight ht hi ih | shrLoanRight ht hi ih
  | adt hs ht hd hα hn hc hi hf hm hj
  | cons hs ht hn hc hm hi ih
  | symbolicElim hs ht hi ih
  | ifThenElseTrue hs ht hi hj ih | ifThenElseFalse hs ht hi hj ih =>
      cases ht.symm.trans heq
  | fnPtr hs ht => cases ht.symm.trans heq
  | lower hmρ hle hi ih =>
      exact ih ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun _ h hd => by
          cases h
          exact hm.2 _ hmρ (BC.LftDead.leDead hd hle)⟩ heq hwf hread
  | symbolicSubtype hs ht hi ih =>
      subst hs
      cases ht.symm.trans heq
      have he := hi.literal_singleton
      intro π
      exact ⟨_, _, π, .base rfl (by cases he; rfl)⟩
  | virtualMutLoanSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih hm heq hwf
        (hread.append (.virtualMutLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterVirtualMutLoan rfl (Or.inl rfl) hp⟩
  | fakeMutLoanSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih hm heq hwf
        (hread.append (.fakeMutLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterFakeMutLoan rfl hp⟩
  | ghost hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih hm heq hwf
        (hread.append (.ghost rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterGhost rfl hp⟩
  | activatedResBorrowSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih hm heq hwf
        (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterActivatedResBorrow rfl hp⟩
  | activatedResLoanSkip hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih hm heq hwf
        (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterActivatedResLoan rfl hp⟩
  | botEnter hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih hm heq hwf
        (hread.append (.bot rfl rfl (.base rfl rfl))) (π ++ [PathElem.bot])
      exact ⟨vis, transparent, π', .enterVirtualBottom rfl hp⟩
  | shrLoanLeft hs hi ih =>
      subst hs
      intro π
      obtain ⟨vis, transparent, π', hp⟩ := ih hm heq hwf
        (hread.append (.shrLoan rfl rfl (.base rfl rfl))) (π ++ [PathElem.loan])
      exact ⟨vis, transparent, π', .enterSharedLoan rfl (by decide) hp⟩
  | mutLoan hs hl hmem hi | virtualMutLoan hs hl hmem hi =>
      subst hs
      subst heq
      have hall := hwf.allLive_of_envRead hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hl).not_live hall.1
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm hnotDead hi
        (by simp) (.symbolic rfl rfl)).elim
  | mutLoanExists hs hmρ hl hmem hi | virtualMutLoanExists hs hmρ hl hmem hi =>
      subst hs
      subst heq
      subst hmρ
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ rfl (BC.LftDead.leDead hd hl)
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm hnotDead hi
        (by simp) (.symbolic rfl rfl)).elim
  | cyclicMutLoan hs hmem hi =>
      subst hs
      subst heq
      exact (sharedView_not_copyable hwf hclosed hacyc hread hmem hm.2 hi
        (by simp) (.symbolic rfl)).elim
  | resBorrow hs ha hb hmem hc hi =>
      subst hs
      subst heq
      have hall := hwf.allLive_of_envRead hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hall.1
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm hnotDead hi).copy
        (Δc := Δ.toBC) (by simp) (.symbolic rfl rfl)).elim
  | resBorrowExists hs hmρ ha hb hmem hc hi =>
      subst hs
      subst heq
      subst hmρ
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ rfl (BC.LftDead.leDead hd ha)
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm hnotDead hi).copy
        (Δc := Δ.toBC) (by simp) (.symbolic rfl rfl)).elim
  | resLoan hs ha hb hc hi hmem hj ih =>
      subst hs
      subst heq
      have hall := hwf.allLive_of_envRead hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hall.2.2.1
      exact ((ExtReservedRoot.resLoan hm hnotDead hj).copy
        (Δc := Δ.toBC) (by simp) (.symbolic rfl rfl)).elim
  | resLoanExists hs hmρ _ ha hb hc hi hmem hj ih =>
      subst hs
      subst heq
      subst hmρ
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ rfl (BC.LftDead.leDead hd hb)
      exact ((ExtReservedRoot.resLoan hm hnotDead hj).copy
        (Δc := Δ.toBC) (by simp) (.symbolic rfl rfl)).elim
  | cyclicResLoan hs hb hmem hi =>
      subst hs
      subst heq
      have hall := hwf.allLive_of_envRead hread
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hall.1
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm hnotDead hi
        (by simp) (.symbolic rfl rfl)).elim
  | cyclicResLoanExists hs hmρ hb hmem hi =>
      subst hs
      subst heq
      subst hmρ
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hm.2 _ rfl (BC.LftDead.leDead hd hb)
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm hnotDead hi
        (by simp) (.symbolic rfl rfl)).elim

theorem shared_symbolic_singleton_place {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place} {π ρ : Path} {v : Value}
    {s : SymbolId} {lit : BC.Literal.Val}
    {m : BC.ExtSubtypeMode} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .immut v π) (hm : ExtModeLive Γ m)
    (hview : SharedSubtypeVT D Δ Γ m v (.symbolic s (.val lit)))
    (hread : EnvRead Ω ρ v) :
    ∃ vis transparent π' ρ',
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, lit⟩) π' ∧
      EnvRead Ω ρ' (.lit (some (s, vis)) ⟨transparent, lit⟩) := by
  obtain ⟨vis, transparent, π', he⟩ := shared_symbolic_singleton_path hm hview rfl
    hinv.core.wellFormedAndLive hinv.closedCycles hinv.borrowDepAcyclic hread π
  obtain ⟨ρ', hr⟩ := he.envRead_output hread
  refine ⟨vis, transparent, π', ρ', ?_, hr⟩
  cases hp with
  | base hf hl hp =>
      exact .base hf hl (by simpa only [List.append_nil] using hp.then he)

theorem access_symbolic_singleton_place {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place} {π : BC.Path}
    {s : SymbolId} {lit : BC.Literal.Val}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (ha : BC.EnvAccess Γ Ω.toBC p .immut (.symbolic s (.val lit)) π) :
    ∃ vis transparent π' ρ',
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, lit⟩) π' ∧
      EnvRead Ω ρ' (.lit (some (s, vis)) ⟨transparent, lit⟩) := by
  have hsatL : Env.LoansHiddenSat Γ Ω :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hinv.hiddenWf.2.1.2.2)
  obtain ⟨v, π', ρ', hp, ⟨m, hm, hv, -⟩, hr, -⟩ :=
    access_shared hinv.core.wellFormedAndLive hsatL
      (by simpa [Env.consAnonList] using hinv.hiddenWf.2.2) hinv.borrowDepAcyclic ha
  exact shared_symbolic_singleton_place hinv hp hm hv hr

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

private theorem conditional_child {s : SymbolId} {b : Bool} {v : Value}
    {τ_i_0 τ : BC.Value} {e : PathElem} {c : Value}
    (h : (Value.ifThenElse s b v τ_i_0 τ).childAt e = some c) :
    e = .ifThenElse ∧ c = v := by
  cases e with
  | deref | loan | bot | var | cycle | field => simp [Value.childAt] at h
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩

private theorem conditional_family_read {α : Type} (F : α → Value)
    {root out current : Value} {P Q : PathElems} {a : α}
    {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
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
    {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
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
    {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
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
    {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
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
    {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Value} {c : Value}
    (hw : Write (.mutBorrow ℓ a₀ a p₀ p c) P new out) (hne : P ≠ []) :
    ∃ c', out = .mutBorrow ℓ a₀ a p₀ p c' := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | derefMutBorrow hv hp ho hi =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv | resLoan hv
  | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | fieldTuple hv
  | fieldAdt hv | ifThenElse hv | ghost hv => cases hv

private theorem write_mutBorrow_source {old new : Value} {P : PathElems}
    {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Value} {c : Value}
    (hw : Write old P new (.mutBorrow ℓ a₀ a p₀ p c)) (hne : P ≠ []) :
    ∃ c', old = .mutBorrow ℓ a₀ a p₀ p c' := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | derefMutBorrow hv hp ho hi =>
      cases ho
      exact ⟨_, hv⟩
  | var hv hp ho | derefBox hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho
  | shrLoan hv hp ho | bot hv hp ho | resLoan hv hp ho | cyclicResLoan hv hp ho
  | activatedResLoan hv hp ho | activatedResBorrow hv hp ho | fieldTuple hv hg hp ho
  | fieldAdt hv hg hp ho | ifThenElse hv hp ho | ghost hv hp ho => cases ho

private theorem write_resLoan_target {out new : Value} {P : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hw : Write (.resLoan res ℓ a₀ a p c vis b₀ b f ts) P new out) (hne : P ≠ []) :
    ∃ c', out = .resLoan res ℓ a₀ a p c' vis b₀ b f ts := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | resLoan hv hp ho hi =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | derefMutBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
  | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | fieldTuple hv
  | fieldAdt hv | ifThenElse hv | ghost hv => cases hv

private theorem write_resLoan_source {old new : Value} {P : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hw : Write old P new (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) (hne : P ≠ []) :
    ∃ c', old = .resLoan res ℓ a₀ a p c' vis b₀ b f ts := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | resLoan hv hp ho hi =>
      cases ho
      exact ⟨_, hv⟩
  | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho
  | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho | cyclicResLoan hv hp ho
  | activatedResLoan hv hp ho | activatedResBorrow hv hp ho | fieldTuple hv hg hp ho
  | fieldAdt hv hg hp ho | ifThenElse hv hp ho | ghost hv hp ho => cases ho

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
    {s : SymbolId} {b vis transparent : Bool} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hl : Ω.lookup cut.pos = some root) (hc : MutRead root cut.projs current)
    (hw : EnvWrite Ω cut (.ifThenElse s b current τ τ) Ω')
    (hu : root.UnfoldedPath cut.projs) (hn : PathElem.bot ∉ cut.projs)
    (hflag : EnvRead Ω ρflag (.lit (some (s, vis)) ⟨transparent, .bool b⟩))
    (hcompat : BC.Compat D current.toBC τ)
    (hlive : τ.AllValidLifetimes Γ) (hτ : τ.WellFormed D Δ.toBC) :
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
      {p₀ p : BC.Value} {c : Value} (hr : EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c)) :
      ∃ ρ c', ConditionalEnvPath cut π ρ ∧ EnvRead Ω' ρ (.mutBorrow ℓ a₀ a p₀ p c') :=
    conditional_env_family_read (Value.mutBorrow ℓ a₀ a p₀ p) hl hc hw
      (fun _ hn hw => write_mutBorrow_target hw hn) hr
  have backMb {ρ : Path} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Value} {c : Value} (hr : EnvRead Ω' ρ (.mutBorrow ℓ a₀ a p₀ p c)) :
      ∃ π c', ConditionalEnvPath cut π ρ ∧ EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c') := by
    rcases conditional_env_family_origin (Value.mutBorrow ℓ a₀ a p₀ p) hl hc hw
      (fun _ hn hw => write_mutBorrow_source hw hn) hr with ho | ⟨_, he⟩
    · exact ho
    · cases he
  have forwardRl {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {c : Value}
      (hr : EnvRead Ω π (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
      ∃ ρ c', ConditionalEnvPath cut π ρ ∧ EnvRead Ω' ρ (.resLoan res ℓ a₀ a p c' vis b₀ b f ts) :=
    conditional_env_family_read (fun c => Value.resLoan res ℓ a₀ a p c vis b₀ b f ts) hl hc hw
      (fun _ hn hw => write_resLoan_target hw hn) hr
  have backRl {ρ : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {c : Value}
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
      ⟨A, b₀, b, f₀, f, p, ts, rfl⟩
    · obtain ⟨π, c₀, he, hr⟩ := backMb hr; exact ⟨π, _, he, hr, rfl⟩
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
  have hbindings : ∀ q ∈ Ω'.bindings, Value.WellFormed D Δ Γ ∅ q.2 := by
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
        have hnew : (Value.ifThenElse s b current τ τ).WellFormed D Δ Γ ∅ :=
          ⟨hcw, hτ, hcompat, pinned_refl τ, hτ⟩
        have hshape : (Value.ifThenElse s b current τ τ).toBC.shape = current.toBC.shape := by
          cases b with
          | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using hcompat.toShape.symm
          | true => simp only [Value.toBC, ↓reduceIte, BC.Value.shape]
        exact update_forall (P := fun v => Value.WellFormed D Δ Γ ∅ v) hq hwf.bindingsWf
          (hrw.write_pres hwrite hc hnew hshape hn hu hwf.declsWf)
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := ?_
    crbToCrl := ?_
    cmbContent := by
      intro π ℓ A b p₀ p c₀ c v hr
      obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
      obtain ⟨π', vis, a, f, fs, hr', hty⟩ := hwf.cmbContent hr₀
      obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
      exact ⟨ρ, vis, a, f, fs, hr'', hty⟩
    crlContent := by
      intro π vis ℓ A b₀ b f fs c hr
      obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
      obtain ⟨π', b', f₀', f', p, fs', hr', hty⟩ := hwf.crlContent hr₀
      obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
      exact ⟨ρ, b', f₀', f', p, fs', hr'', hty⟩
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_
    allLive := ?_ }
  · intro π vis ℓ a₀ a f fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', b₀, b, p₀, p, c, hr', hrel⟩ := hwf.mlToMb hr₀
    obtain ⟨ρ, c', _, hr''⟩ := forwardMb hr'
    exact ⟨ρ, b₀, b, p₀, p, c', hr'', hrel⟩
  · intro π ℓ a₀ a p₀ p c hr
    obtain ⟨π₀, c₀, _, hr₀⟩ := backMb hr
    obtain ⟨π', vis, b₀, b, f, fs, hr', hrel⟩ := hwf.mbToMl hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, vis, b₀, b, f, fs, hr'', hrel⟩
  · intro π vis ℓ A a f fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', b, p₀, p, c₀, c, v, hr', hty⟩ := hwf.cmlToCmb hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, b, p₀, p, c₀, c, v, hr'', hty⟩
  · intro π ℓ A b p₀ p c₀ c v hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', vis, a, f, fs, hr', hty⟩ := hwf.cmbToCml hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, vis, a, f, fs, hr'', hty⟩
  · intro π res vis ℓ a₀ b₀ b a p f fs c hr
    obtain ⟨π₀, c₀, _, hr₀⟩ := backRl hr
    obtain ⟨π', res', a', b', p', f₀', f', fs', hr', hp, hf⟩ := hwf.rlToRb hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, res', a', b', p', f₀', f', fs', hr'', hp, hf⟩
  · intro π res ℓ a₀ a b₀ b p f₀ f fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', res', vis, a', b', p', f', fs', c, hr', hp, hf⟩ := hwf.rbToRl hr₀
    obtain ⟨ρ, c', _, hr''⟩ := forwardRl hr'
    exact ⟨ρ, res', vis, a', b', p', f', fs', c', hr'', hp, hf⟩
  · intro π vis ℓ A b₀ b f fs c hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', b', f₀', f', p, fs', hr', hty, hf⟩ := hwf.crlToCrb hr₀
    obtain ⟨ρ, _, hr''⟩ := forward rfl hr'
    exact ⟨ρ, b', f₀', f', p, fs', hr'', hty, hf⟩
  · intro π ℓ A b₀ b f₀ f p fs hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π', vis, b', f', fs', c, hr', hty, hf⟩ := hwf.crbToCrl hr₀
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
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π₀, _, hr₀⟩ := back rfl (by simp) hr
    obtain ⟨π_l, vis, β, v_l, hr', hle, U, hαU, hU, hsub⟩ := hwf.sbToSl hr₀
    obtain ⟨ρ_l, _, hr_l⟩ := forward rfl hr'
    exact ⟨ρ_l, vis, β, v_l, hr_l, hle, U, hαU,
      hU.relocate (fun hr => (forward rfl hr).imp fun _ h => h.2)
        ⟨fun hr => (forward rfl hr).imp fun _ h => h.2,
          fun hr => (forward rfl hr).imp fun _ h => h.2⟩, hsub⟩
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
  · cases hw with
    | @base old out hlook hwrite he =>
        cases Option.some.inj (hlook.symm.trans hl)
        subst Ω'
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨binder, root'⟩ := q
        change root' = root at he
        subst root'
        have hv := hwf.allLive_of_envRead (EnvRead.base hl hc.toRead)
        exact update_forall (P := Value.AllValidLifetimes Γ) hq hwf.allLive
          ((hwf.allLive (binder, root) (List.mem_of_getElem? hq)).write hwrite ⟨hv, hlive, hlive⟩)

theorem conditional_write_preserves {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place} {cut ρflag : Path} {v : Value}
    {s : SymbolId} {b vis transparent : Bool} {τ : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut v cut)
    (hu : Ω.UnfoldedPath cut) (hm : Ω.MutablePath cut v)
    (hn : PathElem.bot ∉ cut.projs)
    (hflag : EnvRead Ω ρflag (.lit (some (s, vis)) ⟨transparent, .bool b⟩))
    (hcompat : BC.Compat D v.toBC τ)
    (hliveBC : τ.AllValidLifetimes Γ.toBC) (hτ : τ.WellFormed D Δ.toBC)
    (hw : EnvWrite Ω cut (.ifThenElse s b v τ τ) Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hlive : τ.AllValidLifetimes Γ := hliveBC.mono (fun _ hα => LftCtx.live_of_toBC_live hα)
  have hr : EnvRead Ω cut v := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  have hwf : Env.WellFormedAndLive D Δ Γ Ω' := by
    cases hr with
    | base hl hi =>
        exact conditional_write_wellFormed hinv.core.wellFormedAndLive hl (hm _ hl)
          hw (hu _ hl) hn hflag hcompat hlive hτ
  refine ⟨⟨hwf, Env.AnonDroppable.write_place hinv.core.anonDroppable hp hinv.closedCycles hw,
    Env.OuterFramesFrozen.write_place hinv.core.outerFrozen hp hinv.closedCycles hw⟩, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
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
  · have hwf₀ : HiddenWf D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    have hwf₁ : HiddenWf D Γ Ω' :=
      HiddenWf.wrapAt (e := .ifThenElse) (X := τ.lifetimes) hr hw
        (fun _ _ hr hadt => Read.adt_of_oneChild (by simp) (fun e' c hc => by
          cases e' with
          | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
          | deref => simp [Value.childAt] at hc
          | loan => simp [Value.childAt] at hc
          | bot => simp [Value.childAt] at hc
          | var => simp [Value.childAt] at hc
          | cycle => simp [Value.childAt] at hc
          | field i => simp [Value.childAt] at hc) hr hadt)
        (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
        (by
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.lifetimes]
              rw [Finset.union_comm]
          | true => simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes, Finset.Subset.refl])
        (fun _ _ _ a ha => LftCtx.not_hidden_of_toBC_live (hliveBC.live_of_mem τ ha)) hwf₀
    simpa only [Env.consAnonList_nil] using hwf₁
  · have hcv₀ : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    have hcv₁ : HiddenConstraintsValid Γ Ω' := by
      cases hr with
      | base hl hi =>
          exact HiddenConstraintsValid.writeMut hl (hm _ hl)
            (fun S vis ℓ ρ v_l hS => ⟨.ifThenElse :: S, Read.cons_iff.mpr ⟨v, rfl, hS⟩⟩)
            (fun S _ _ _ _ _ _ _ _ hS => ⟨.ifThenElse :: S, Read.cons_iff.mpr ⟨v, rfl, hS⟩⟩)
            (fun S _ _ _ _ _ _ _ _ hS => ⟨.ifThenElse :: S, Read.cons_iff.mpr ⟨v, rfl, hS⟩⟩) hw hcv₀
    simpa only [Env.consAnonList_nil] using hcv₁
  · have hcc₀ : CyclicSetsCovered Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered
    have hsh : WwShape Γ v (.ifThenElse s b v τ τ) [.ifThenElse] := by
      refine .wrap (fun e c hc => ?_) rfl (fun h => .ifThenElse rfl h)
      cases e with
      | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | deref => simp [Value.childAt] at hc
      | loan => simp [Value.childAt] at hc
      | bot => simp [Value.childAt] at hc
      | var => simp [Value.childAt] at hc
      | cycle => simp [Value.childAt] at hc
      | field i => simp [Value.childAt] at hc
    have hcc₁ : CyclicSetsCovered Γ Ω' := by
      cases hr with
      | base hl hi =>
          cases hw with
          | base hl' hwrite he =>
              cases Option.some.inj (hl'.symm.trans hl)
              subst he
              exact CyclicSetsCovered.wrapWrite hl (hm _ hl) hwrite hsh rfl hcc₀
    simpa only [Env.consAnonList_nil] using hcc₁
  · have hsc₀ : ShcClosed Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.shcClosed
    have hback : ∀ {R : PathElems} {x : Value}, Read (.ifThenElse s b v τ τ) R x →
        x ≠ .ifThenElse s b v τ τ → ∃ Q, Read v Q x := by
      intro R x hR hne
      cases R with
      | nil => exact absurd (hR.det (.base rfl rfl)) hne
      | cons e R =>
          obtain ⟨c, hc, hR'⟩ := Read.cons_iff.mp hR
          cases e with
          | ifThenElse =>
              cases Option.some.inj hc
              exact ⟨R, hR'⟩
          | deref => simp [Value.childAt] at hc
          | loan => simp [Value.childAt] at hc
          | bot => simp [Value.childAt] at hc
          | var => simp [Value.childAt] at hc
          | cycle => simp [Value.childAt] at hc
          | field i => simp [Value.childAt] at hc
    cases hr with
    | base hl hi =>
        simpa only [Env.consAnonList_nil] using
          ShcClosed.writeMut hl (hm _ hl) (fun _ _ _ _ _ _ hR => hback hR (fun he => by cases he))
            (fun _ _ _ _ _ hR => hback hR (fun he => by cases he)) hw hsc₀

theorem addIfThenElse_sim_of_permutation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolId} {τ τ' : BC.Value}
    (η : Equiv.Perm SymbolId) (b : Bool)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hflagBC : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols η) p .immut
      (.symbolic s (.val (.bool b))) π)
    (hplaceBC : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols η) p' .mut τ π')
    (hcompat : BC.Compat D τ τ') (hliveBC : τ'.AllValidLifetimes Γ.toBC)
    (hwf : τ'.WellFormed D Δ.toBC)
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols η) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω_r') :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBCWithSymbols η = Ω_r' := by
  have hflag : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .immut (.symbolic s (.val (.bool b))) π :=
    hinv.envAccess_of_toBC_of_cap (fun _ hk => by cases hk) hflagBC
  have hplace : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p' .mut τ π' :=
    hinv.envAccess_of_toBC_of_cap (fun _ hk => by cases hk) hplaceBC
  have hlive : τ'.AllValidLifetimes Γ := hliveBC.mono (fun _ hα => LftCtx.live_of_toBC_live hα)
  have hg := hflag.substSymbols η.symm
  have ha := hplace.substSymbols η.symm
  have hw := hwrite.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hg ha hw
  simp only [BC.Value.substSymbols] at hg
  obtain ⟨vis, transparent, πflag, ρflag, hpflag, hrflag⟩ := access_symbolic_singleton_place hinv hsat hg
  obtain ⟨i, Pi⟩ := π'
  obtain ⟨v, j, Pi_l, hp, hto, hl, hu, hm, hreal⟩ :=
    access_toBC_mut_supported (Ω := Ω) hinv.core.wellFormedAndLive hinv.closedCycles ha
  have hcompat₀ : BC.Compat D v.toBC (τ'.substSymbols η.symm) := by
    rw [hto]
    exact hcompat.substSymbolsRec
      (access_toBCWithSymbols_wellFormed η hinv.core.wellFormedAndLive hplace) hwf.toL
      (access_toBCWithSymbols_valid η hinv.core.wellFormedAndLive hplace).toLCv
      (BC.Value.ClosedIn.toLCv hwf.closed) η.symm
  have hlive₀ := (allValidLifetimes_substSymbols η.symm Γ τ').mpr hlive
  have hliveBC₀ := (allValidLifetimes_substSymbols η.symm Γ.toBC τ').mpr hliveBC
  have hwf₀ := hwf.substSymbols η.symm
  obtain ⟨Ω', hwrite₀⟩ :=
    writeExists_of_place hp
      (.ifThenElse (η.symm s) b v (τ'.substSymbols η.symm) (τ'.substSymbols η.symm))
  have hi := conditional_write_preserves hinv hp hu hm
    (Value.RealizesPath.env_bot_not_mem hreal hp.read_at_output) hrflag hcompat₀ hliveBC₀ hwf₀
    hwrite₀
  have hnew : (Value.ifThenElse (η.symm s) b v (τ'.substSymbols η.symm)
      (τ'.substSymbols η.symm)).toBC =
      (if b then BC.Value.ifThenElse s τ τ' else .ifThenElse s τ' τ).substSymbols η.symm := by
    cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.substSymbols, hto]
    | true => simp only [Value.toBC, ↓reduceIte, BC.Value.substSymbols, hto]
  have he := envWrite_toBC hp ha hwrite₀ hw hnew hinv.closedCycles hm hu hreal
  refine ⟨Ω', ?_, hi,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩
  cases b with
  | false => exact .single (.addIfThenElseFalse hpflag rfl hp hcompat₀ hlive₀ hwf₀ hwrite₀ rfl)
  | true => exact .single (.addIfThenElseTrue hpflag rfl hp hcompat₀ hlive₀ hwf₀ hwrite₀ rfl)

theorem addIfThenElse_simWithSymbols {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolId} {τ τ' : BC.Value}
    (hinjective : Function.Injective σ) (b : Bool)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hflag : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols σ) p .immut
      (.symbolic s (.val (.bool b))) π)
    (hplace : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols σ) p' .mut τ π')
    (hcompat : BC.Compat D τ τ') (hlive : τ'.AllValidLifetimes Γ.toBC)
    (hwf : τ'.WellFormed D Δ.toBC)
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols σ) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω_r') :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbols σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbols
  have hinput : Ω.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
    Ω.toBCWithSymbols_congr_of_symbols hη
  rw [← hinput] at hflag hplace hwrite
  obtain ⟨Ω', hr, hi, he⟩ :=
    addIfThenElse_sim_of_permutation η b hinv hsat hflag hplace hcompat hlive hwf hwrite
  exact ⟨Ω', hr, hi, η, η.injective, he⟩

end BorrowCheck.LLBCA
