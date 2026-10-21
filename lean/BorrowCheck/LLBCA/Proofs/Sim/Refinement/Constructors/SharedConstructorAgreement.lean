module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation
public import BorrowCheck.Tactics.PolarityCirc

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  ⟨h.mutLoan_cons_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.cons T n τs fields)) :
    BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem SharedSubtypeMixed.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value} {ε : Polarity}
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ SharedSubtypeMixed D Δ Γ G ε σ (.cons T n τs fields) :=
  ⟨h.pkill.mutLoan_cons_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

/-- A partial constructor observation, not a physical path: conditional left
    alternatives and loan futures determine the tag; folded structs have tag zero. -/
private noncomputable def constructorTag (D : BC.DeclCtx) (v : BC.Value) : Option Nat := by
  classical
  exact match v with
  | .cons _ n _ _ => some n
  | .adt T _ _ =>
      if ∃ td, D.HasTypeDecl T td ∧ td.constructors.length = 1 then some 0 else none
  | .mutLoan _ child | .shrLoan _ child | .ifThenElse _ child _ =>
      constructorTag D child
  | .resLoan _ _ _ _ future => constructorTag D future
  | _ => none
termination_by sizeOf v

private theorem constructorTag_shared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v w : BC.Value} (h : BC.SharedSubtype D Δ Γ v w) :
    D.WellFormed → v.WellFormedV D Δ → ∀ n,
      constructorTag D w = some n → constructorTag D v = some n := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun _ v w _ => D.WellFormed → v.WellFormedV D Δ → ∀ n,
      constructorTag D w = some n → constructorTag D v = some n)
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
    intro Γ Γ' v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ _ _ _ _ _ _ _ _ _ _ hD _ k hk
    subst hv₁
    simp [constructorTag] at hk
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Γ v mid w hs ht ihs iht hD hw n hn
    exact ihs hD hw n (iht hD ⟨(hs.closed_iff hD).mp hw.1, (hs.wellFormedL_iff hD hw.1).mp hw.2⟩
      n hn)
  case literalValue =>
    intro Γ v w lit hv hw hD hsrc n hn
    subst_vars
    cases lit with
    | bool | u32 | i32 => simp [BC.Literal.Val.toType, constructorTag] at hn
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | box | tuple | bot
    | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    rename_i hn
    simp only [constructorTag, reduceCtorEq] at hn
  case mutLoan =>
    intro Γ v w a b child child' hv hw hab hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Value.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case shrLoan =>
    intro Γ v w a b child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case resLoan =>
    intro Γ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihf hD (BC.Value.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn
  case resLoanActivate | resLoanDeadRight =>
    intro Γ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case mutLoanDeadLeft =>
    intro Γ v w a child child' hv hw hd hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case shrLoanLeft =>
    intro Γ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case mutLoanRight | shrLoanRight =>
    intro Γ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn
    exact ih hD hsrc n hn
  case adt =>
    intro Γ v w T td as as' ts ts' hv hw hd hla hl hlt ht ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case cons =>
    intro Γ v w T index ts ts' fields fields' hv hw hlt ht hlf hf ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case consAdt =>
    intro Γ v w T td index as ts ts' fields typed hv hw hd hla hlt hargs hi hf hlf hs ih hD hsrc n hn
    subst_vars
    simp only [constructorTag] at hn ⊢
    split at hn
    · rename_i hone
      obtain ⟨td', hd', hlen⟩ := hone
      have he := hd.unique hd'
      subst td'
      have hz : index = 0 := by omega
      simpa only [hz] using hn
    · cases hn
  case adtStruct =>
    intro Γ v w T td as ts ts' fields typed hv hw hd hla hone hlt hargs hf hlf hs ih hD hsrc n hn
    subst_vars
    have hex : ∃ td', D.HasTypeDecl T td' ∧ td'.constructors.length = 1 :=
      ⟨td, hd, hone⟩
    simpa only [constructorTag, if_pos hex] using hn
  case ifThenElse =>
    intro Γ v w left right left' right' s hv hw hl hr ihl ihr hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihl hD (BC.Value.WellFormedV.ifThenElse_iff.mp hsrc).2.1 n hn
  case covariant | contravariant | invariant =>
    intros
    trivial

theorem _root_.BorrowCheck.BC.SharedSubtype.common_source_cons_index
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ σ (.cons T c τs fields))
    (h' : BC.SharedSubtype D Δ Γ σ (.cons U n σs fields'))
    (hD : D.WellFormed) (hw : σ.WellFormedL D Δ) (hcl : σ.Closed := by lcv_close) : c = n := by
  have hc := constructorTag_shared h hD ⟨hcl, hw⟩ c (by simp only [constructorTag])
  have hn := constructorTag_shared h' hD ⟨hcl, hw⟩ n (by simp only [constructorTag])
  exact Option.some.inj (hc.symm.trans hn)

/-- `constructorTag_shared` under `⊢_G ≤ˢ`. -/
private theorem constructorTag_sharedM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {v w : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ v w) :
    D.WellFormed → v.WellFormedV D Δ.toBC → ∀ n,
      constructorTag D w = some n → constructorTag D v = some n := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun _ _ ε v w _ => ε = .circ → D.WellFormed → v.WellFormedV D Δ.toBC → ∀ n,
      constructorTag D w = some n → constructorTag D v = some n)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl
  case fnPtr =>
    pn_circ_intros
    subst_vars
    rename_i hk _
    simp [constructorTag] at hk
  case fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal => pn_circ_absurd
  case refl =>
    pn_circ_intros
    subst_vars
    assumption
  case transRule =>
    pn_circ_intros; rename_i Γ G v mid w hs ht ihs iht hD hw n hn
    exact ihs hD hw n (iht hD ⟨(hs.closed_iff hD).mp hw.1, (hs.wellFormedL_iff hD hw.1).mp hw.2⟩
      n hn)
  case literalValue =>
    pn_circ_intros; rename_i Γ G v w lit hv hw hD hsrc n hn
    subst_vars
    cases lit with
    | bool | u32 | i32 => simp [BC.Literal.Val.toType, constructorTag] at hn
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | box | tuple | bot
    | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    rename_i hn
    simp only [constructorTag, reduceCtorEq] at hn
  case mutLoan =>
    pn_circ_intros; rename_i Γ G v w a b child child' hv hw hab hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Value.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case shrLoan =>
    pn_circ_intros; rename_i Γ G v w a b child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case resLoan =>
    pn_circ_intros; rename_i Γ G v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihf hD (BC.Value.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn
  case resLoanActivate | resLoanDeadRight =>
    pn_circ_intros; rename_i Γ G v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i Γ G v w a child child' hv hw hd hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case shrLoanLeft =>
    pn_circ_intros; rename_i Γ G v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case mutLoanRight | shrLoanRight =>
    pn_circ_intros; rename_i Γ G v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn
    exact ih hD hsrc n hn
  case adt =>
    pn_circ_intros; rename_i Γ G v w T td as as' ts ts' hv hw hd hla hlt hl ht ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case cons =>
    pn_circ_intros; rename_i Γ G v w T index ts ts' fields fields' hv hw hlt ht hlf hf ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case consAdt =>
    pn_circ_intros; rename_i Γ G v w T td index as ts ts' fields typed hv hw hd hla hlt hargs hi hf hlf hs ih
      hD hsrc n hn
    subst_vars
    simp only [constructorTag] at hn ⊢
    split at hn
    · rename_i hone
      obtain ⟨td', hd', hlen⟩ := hone
      have he := hd.unique hd'
      subst td'
      have hz : index = 0 := by omega
      simpa only [hz] using hn
    · cases hn
  case adtStruct =>
    pn_circ_intros; rename_i Γ G v w T td as ts ts' fields typed hv hw hd hla hone hlt hargs hf hlf hs ih
      hD hsrc n hn
    subst_vars
    have hex : ∃ td', D.HasTypeDecl T td' ∧ td'.constructors.length = 1 :=
      ⟨td, hd, hone⟩
    simpa only [constructorTag, if_pos hex] using hn
  case ifThenElse =>
    pn_circ_intros; rename_i Γ G v w left right left' right' s hv hw hl hr ihl ihr hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihl hD (BC.Value.WellFormedV.ifThenElse_iff.mp hsrc).2.1 n hn
  case covariant | contravariant | invariant =>
    intros
    trivial

/-- `BC.SharedSubtype.common_source_cons_index` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.common_source_cons_index
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {σ : BC.Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ σ (.cons T c τs fields))
    (h' : SharedSubtypeMixed D Δ Γ G .circ σ (.cons U n σs fields'))
    (hD : D.WellFormed) (hw : σ.WellFormedL D Δ.toBC) (hcl : σ.Closed := by lcv_close) :
    c = n := by
  have hc := constructorTag_sharedM h hD ⟨hcl, hw⟩ c (by simp only [constructorTag])
  have hn := constructorTag_sharedM h' hD ⟨hcl, hw⟩ n (by simp only [constructorTag])
  exact Option.some.inj (hc.symm.trans hn)

private def Value.consTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => some v
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | .bot v _ => v
  | _ => none

private theorem SharedSubtypeVT.cons_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v child : Value} {T : String} {c : Nat}
    {τs fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ v (.cons T c τs fields))
    (hal : v.AllValidLifetimes Γ)
    (hc : v.consTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ child (.cons T c τs fields) := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]
  | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
  | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
      subst hv
      simp only [Value.consTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hn : ¬ BC.LftDead Γ _ := not_dead_of_live_le hal.1 hle
      exact (hn hs.mutLoan_cons_inv.1).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight | fnPtr =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]

private theorem SharedSubtypeVT.cml_cons_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {T : String} {c : Nat}
    {τs' fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
      (.cons T c τs' fields)) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      SharedSubtypeGhost D Δ Γ τ_view (.cons T c τs' fields) := by
  cases h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
  | cyclicMutLoan hv hm hs => cases hv; exact ⟨_, hm, hs.mutLoan_cons_inv.2.pkill⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.conditional_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {s : SymbolId} {b : Bool} {child : Value} {other₀ other : BC.Value}
    {T : String} {c : Nat} {ts fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.ifThenElse s b child other₀ other) (.cons T c ts fields)) :
    SharedSubtypeVT D Δ Γ child (.cons T c ts fields) := by
  cases h with
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht
  | bot ht | mutLoanRight ht | shrLoanRight ht
  | resLoanDeadRight ht | resBorrowRight ht => cases ht
  | lit hv | symbolicElim hv | symbolicSubtype hv | var hv | tuple hv
  | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
  | virtualMutLoan hv | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv
  | shrLoan hv | shrLoanLeft hv | box hv | botBot hv | botEnter hv | adt hv | cons hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv

/-- Two supported constructor views of the same actual value have the same
    index. At a cyclic loan, both observations have the actual retained image
    as a shared lower bound; no equality of their selected futures is used. -/
theorem SharedSubtypeVT.cons_index_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {π : Path} {v : Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Value}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω π v)
    (h : SharedSubtypeVT D Δ Γ v (.cons T c τs fields))
    (h' : SharedSubtypeVT D Δ Γ v (.cons U n σs fields')) : c = n := by
  cases h with
  | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
      cases ht
  | cons hv ht hlenτ hh hlen hs =>
      subst v
      cases ht
      cases h' with
      | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
      | cons hv ht hlenτ hh hlen hs => cases hv; cases ht; rfl
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
      | shrBorrow | deadShrBorrow
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr =>
          simp_all only [reduceCtorEq]
      | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
      | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
      | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
  | activatedResLoanSkip hv hs =>
      subst v
      exact SharedSubtypeVT.cons_index_eq (h := hs) hΩ
        (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | activatedResBorrowSkip hv hs =>
      subst v
      exact SharedSubtypeVT.cons_index_eq (h := hs) hΩ
        (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | resLoan hv ha hb hp hc hm hs =>
      subst v
      have hl := (hΩ.allLive_of_envRead hr).2.2.1
      have hroot := SharedReservedRoot.resLoan (fun hd => (BC.LftDead.leDead hd hb).not_live hl)
        hs.pkill
      exact hroot.elim
  | cyclicResLoan hv hb hm hs =>
      subst v
      have hl := (hΩ.allLive_of_envRead hr).1
      exact ((BC.LftDead.leDead hs.mutLoan_cons_inv.1 hb).not_live hl).elim
  | resBorrow hv ha hb hm hf hs =>
      have hh := hs.pkill.toShape
      simp only [BC.Value.shape, reduceCtorEq] at hh
  | virtualMutLoanSkip hv hs =>
      subst v
      exact SharedSubtypeVT.cons_index_eq (h := hs) hΩ
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | fakeMutLoanSkip hv hs =>
      subst v
      exact SharedSubtypeVT.cons_index_eq (h := hs) hΩ
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | botEnter hv hs =>
      subst v
      exact SharedSubtypeVT.cons_index_eq (h := hs) hΩ
        (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | shrLoanLeft hv hs =>
      subst v
      exact SharedSubtypeVT.cons_index_eq (h := hs) hΩ
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      have hn : ¬ BC.LftDead Γ _ :=
        not_dead_of_live_le (hΩ.allLive_of_envRead hr).1 hle
      exact (hn hs.mutLoan_cons_inv.1).elim
  | cyclicMutLoan hv hm hs =>
      subst v
      obtain ⟨τ_view, hm', hs'⟩ := h'.cml_cons_future
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, child, hb, htype⟩ := hΩ.cmlToCmb hr
      have hc := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hc
      have hbase := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hb hm
      have hbase' := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hb hm'
      have hleft := SharedSubtypeMixed.transRule hbase.pkill hs.mutLoan_cons_inv.2.pkill
      have hright := SharedSubtypeMixed.transRule hbase'.pkill hs'
      exact hleft.common_source_cons_index hright hΩ.declsWf hw.toBC
  | lit hv ht => simp only [reduceCtorEq] at ht
  | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
  | mutLoanRight | shrLoanRight =>
      simp_all only [reduceCtorEq]
  | fnPtr hv ht => simp only [reduceCtorEq] at ht
  | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
