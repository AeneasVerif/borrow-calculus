module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation
public import BorrowCheck.LLBCA.Proofs.Typing.SharedAdtInversion

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  ⟨h.mutLoan_cons_dead, .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.cons T n τs fields)) :
    BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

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
    (motive_1 := fun _ _ v w _ => D.WellFormed → v.WellFormedV D Δ → ∀ n,
      constructorTag D w = some n → constructorTag D v = some n)
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ''' _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs _ hΓ_fb hv₀ hv₁
      _ _ _ _ _ _ _ _ _ _ _ _ hD _ k hk
    subst hΓ_fb
    unfold BC.Value.replaceDead at hv₀ hv₁
    obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [constructorTag] at hk
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Γ _ v mid w hs ht ihs iht hD hw n hn
    exact ihs hD hw n (iht hD (hs.wf_fwd hD hw.toWF).toV n hn)
  case literalValue =>
    intro Γ _ v w lit hv hw hD hsrc n hn
    subst_vars
    cases lit with
    | bool | int => simp [BC.Literal.Val.toType, constructorTag] at hn
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple | sharedBot | symbolicElim | symbolicSubtype | bot =>
    intros
    subst_vars
    rename_i hn
    simp only [constructorTag, reduceCtorEq] at hn
  case mutLoan =>
    intro Γ _ v w a b child child' hv hw hab hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Value.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case shrLoan =>
    intro Γ _ v w a b child child' hv hw _ hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case sharedResLoan =>
    intro Γ _ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihf hD (BC.Value.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn
  case sharedResLoanActivate =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case resLoanDeadRight =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case mutLoanDeadLeft =>
    intro Γ _ v w a child child' hv hw hd hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case sharedShrLoanLeft =>
    intro Γ _ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case sharedMutLoanRight | shrLoanRight | mutLoanSame =>
    intro Γ _ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn
    exact ih hD hsrc n hn
  case mutLoanRight =>
    intro Γ _ v w a child child' hv hw hs _ ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn
    exact ih hD hsrc n hn
  case adt =>
    intro Γ _ v w T td as as' ts ts' hv hw hd hla hl hlt ht _ hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case cons =>
    intro Γ _ v w T index ts ts' fields fields' hv hw hlt ht hlf hf ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case consAdt =>
    intro Γ _ v w T td index as ts ts' fields typed hv hw hd hla hlt hargs hi hex hf hlf hs ih hD hsrc
      n hn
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
    intro Γ _ v w T td as ts ts' fields typed hv hw hd hla hone hex hlt hargs hf hlf hs ih hD hsrc n hn
    subst_vars
    have hex : ∃ td', D.HasTypeDecl T td' ∧ td'.constructors.length = 1 :=
      ⟨td, hd, hone⟩
    simpa only [constructorTag, if_pos hex] using hn
  case ifThenElse =>
    intro Γ _ v w left right left' right' s hv hw hl hr ihl ihr hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihl hD (BC.Value.WellFormedV.ifThenElse_iff.mp hsrc).2.1 n hn
  case covariant | contravariant | invariant =>
    intros
    trivial
  case shrLoanSubsumed =>
    intro Γ _ v w a _ child child' hv hw hs _ _ ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case shrLoanDeadLeft =>
    intro Γ _ v w a child child' hv hw _ hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Value.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case resLoanActivate =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case resLoan =>
    intro Γ _ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc _ ihf hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihf hD (BC.Value.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn
theorem _root_.BorrowCheck.BC.SharedSubtype.common_source_cons_index
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ σ (.cons T c τs fields))
    (h' : BC.SharedSubtype D Δ Γ σ (.cons U n σs fields'))
    (hD : D.WellFormed) (hw : σ.WellFormedV D Δ) : c = n := by
  have hc := constructorTag_shared h hD hw c (by simp only [constructorTag])
  have hn := constructorTag_shared h' hD hw n (by simp only [constructorTag])
  exact Option.some.inj (hc.symm.trans hn)

open Classical in
private theorem constructorTag_consAdt {D : BC.DeclCtx} {T : String} {T_d : BC.TypeDecl}
    {n k : Nat} (hd : D.HasTypeDecl T T_d) (hi : n < T_d.constructors.length)
    (hk : (if ∃ td, D.HasTypeDecl T td ∧ td.constructors.length = 1 then some 0 else none)
      = some k) :
    some n = some k := by
  split at hk
  case isTrue hone =>
    obtain ⟨td', hd', hlen⟩ := hone
    have he := hd.unique hd'
    subst td'
    have hz : n = 0 := by omega
    rw [hz]
    exact hk
  case isFalse => cases hk

open Classical in
private theorem constructorTag_adtStruct {D : BC.DeclCtx} {T : String} {T_d : BC.TypeDecl}
    {k : Nat} (hd : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hk : some 0 = some k) :
    (if ∃ td, D.HasTypeDecl T td ∧ td.constructors.length = 1 then some 0 else none)
      = some k := by
  rw [if_pos ⟨T_d, hd, hone⟩]
  exact hk

/-- `constructorTag_shared` for extended subtyping, in any mode and context. -/
private theorem constructorTag_ext {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {v w : BC.Value}
    (h : BC.ExtSubtype D Δ Γ Α m v w) :
    ∀ n, constructorTag D w = some n → constructorTag D v = some n := by
  induction h using BC.ExtSubtype.recScalar
  case refl =>
    subst_vars
    exact fun _ hn => hn
  case transRule ihab ihbc =>
    exact fun n hn => ihab n (ihbc n hn)
  case literalValue lit hv hw =>
    subst hv
    subst hw
    intro n hn
    cases lit with
    | bool | int => simp [BC.Literal.Val.toType, constructorTag] at hn
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple
  | bot | sharedBot | symbolicElim | symbolicSubtype | mutBorrowExists
  | sharedResBorrowExists =>
    subst_vars
    intro n hn
    simp only [constructorTag, reduceCtorEq] at hn
  case fnPtr hτ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes hτ'
    intro n hn
    simp [constructorTag] at hn
  case mutLoan | sharedMutLoanExists | shrLoan | resLoan | sharedResLoan
  | sharedResLoanExists =>
    rename_i ih
    subst_vars
    intro n hn
    rw [constructorTag] at hn ⊢
    exact ih n hn
  case mutLoanDeadLeft | shrLoanDeadLeft | sharedShrLoanLeft | shrLoanSubsumed =>
    rename_i ih
    subst_vars
    intro n hn
    rw [constructorTag]
    exact ih n hn
  case mutLoanRight | mutLoanSame | shrLoanRight | sharedMutLoanRight =>
    rename_i ih
    subst_vars
    intro n hn
    rw [constructorTag] at hn
    exact ih n hn
  case resLoanActivate ih =>
    subst_vars
    intro n hn
    rw [constructorTag] at hn
    rw [constructorTag]
    exact ih n hn
  case sharedResLoanActivate | resLoanDeadRight =>
    subst_vars
    intro n hn
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case adt | cons =>
    subst_vars
    intro n hn
    rw [constructorTag] at hn ⊢
    exact hn
  case consAdt | sharedConsAdtView =>
    subst_vars
    intro k hk
    simp only [constructorTag] at hk ⊢
    exact constructorTag_consAdt ‹_› ‹_› hk
  case adtStruct | sharedAdtStructView =>
    subst_vars
    intro k hk
    simp only [constructorTag] at hk ⊢
    exact constructorTag_adtStruct ‹_› ‹_› hk
  case ifThenElse =>
    rename_i ihl _
    subst_vars
    intro n hn
    rw [constructorTag] at hn ⊢
    exact ihl n hn

/-- A mutable loan seen as a constructor through extended subtyping in `ext(Γ)`, in a
    live shared mode, has a dead lifetime. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.mutLoan_cons_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α := by
  rcases h.mutLoan_source_inv hm with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, he⟩ |
    ⟨_, _, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨hd, _⟩ | ⟨_, _, _, _, _, he, _⟩ |
    ⟨_, _, _, _, he, _⟩
  case inl => cases he
  case inr.inl => cases he
  case inr.inr.inl => cases he
  case inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inl => exact hd
  case inr.inr.inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inr.inr => cases he

/-- A reserved loan seen as a constructor through extended subtyping in `ext(Γ)`, in a
    live shared mode, has a dead future lifetime. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.resLoan_cons_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {α β : Option Lifetime} {p c f : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α p c β f) (.cons T n τs fields)) :
    BC.LftDead Γ β := by
  by_contra hd
  have hr := ExtReservedRoot.resLoan hm hd h
  simp only [ExtReservedRoot] at hr

private theorem SharedSubtypeVT.cons_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allow : Bool}
    {m : BC.ExtSubtypeMode} {v child : Value} {T : String} {c : Nat}
    {τs fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v (.cons T c τs fields))
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γwf Αwf allow)
    (hlive : ExtModeLive Γ m)
    (hal : v.AllValidLifetimes Γ)
    (hc : v.transparentChild = some child) :
    SharedSubtypeVT D Δ Γ m child (.cons T c τs fields) :=
  h.transparent_adtSpine hD hw hlive.1 hlive.2 hal hc trivial

private theorem SharedSubtypeVT.cml_tag_future {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value} {c : Nat},
        v = .cyclicMutLoan vis ℓ Α_c α τ_f τs → constructorTag D τ = some c →
        ∃ τ_view, τ_view ∈ τ_f :: τs ∧ constructorTag D τ_view = some c := by
  intro Γ m v τ h
  induction h with
  | cyclicMutLoan hv hm hs =>
      intro vis ℓ Α_c α τ_f τs c hv' htag
      rw [hv'] at hv
      cases hv
      have ht := Pin.induction_back (fun x => constructorTag D x = some c) hs htag
        (fun _ _ _ _ _ _ _ _ hab hb => constructorTag_ext hab c hb)
      rw [constructorTag] at ht
      exact ⟨_, hm, ht⟩
  | existsSubsume _ _ hs ih =>
      intro vis ℓ Α_c α τ_f τs c hv htag
      exact ih hv (constructorTag_ext hs c htag)
  | lower _ _ _ ih =>
      intro vis ℓ Α_c α τ_f τs c hv htag
      exact ih hv htag
  | mutLoanRight ht _ ih | shrLoanRight ht _ ih =>
      intro vis ℓ Α_c α τ_f τs c hv htag
      subst ht
      rw [constructorTag] at htag
      exact ih hv htag
  | resLoanDeadRight ht _ _ _ _ ih =>
      intro vis ℓ Α_c α τ_f τs c hv htag
      subst ht
      rw [constructorTag] at htag
      exact ih hv (by rw [constructorTag]; exact htag)
  | bot ht _ | resBorrowRight ht _ _ =>
      intro vis ℓ Α_c α τ_f τs c _ htag
      subst ht
      simp only [constructorTag, reduceCtorEq] at htag
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro vis ℓ Α_c α τ_f τs c hv'
      subst hv'
      cases hv

private theorem SharedSubtypeVT.cml_cons_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {T : String} {c : Nat}
    {τs' fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
      (.cons T c τs' fields)) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧ constructorTag D τ_view = some c :=
  h.cml_tag_future rfl (by rw [constructorTag])

private theorem SharedSubtypeVT.conditional_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {s : SymbolId} {b : Bool} {child : Value} {other₀ other : BC.Value}
    {T : String} {c : Nat} {ts fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.ifThenElse s b child other₀ other) (.cons T c ts fields)) :
    SharedSubtypeVT D Δ Γ m child (.cons T c ts fields) :=
  (h.ite_not_adtCore rfl trivial).elim

private theorem SharedSubtypeVT.adt_tag_index {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {T : String} {c : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
        {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {n : Nat},
        v = .adt T c cons αs? τs vs ηs → constructorTag D τ = some n → c = n := by
  intro Γ m v τ h
  induction h with
  | cons hv ht =>
      intro T c cons αs? τs vs ηs n hv' htag
      rw [hv'] at hv
      cases hv
      subst ht
      rw [constructorTag] at htag
      exact Option.some.inj htag
  | adt hv ht hT _ _ _ hn =>
      intro T c cons αs? τs vs ηs n hv' htag
      rw [hv'] at hv
      cases hv
      subst ht
      simp only [constructorTag] at htag
      exact Option.some.inj (constructorTag_consAdt hT hn htag)
  | adtView hv ht _ hT _ _ _ hn =>
      intro T c cons αs? τs vs ηs n hv' htag
      rw [hv'] at hv
      cases hv
      subst ht
      simp only [constructorTag] at htag
      exact Option.some.inj (constructorTag_consAdt hT hn htag)
  | existsSubsume _ _ hs ih =>
      intro T c cons αs? τs vs ηs n hv htag
      exact ih hv (constructorTag_ext hs n htag)
  | lower _ _ _ ih =>
      intro T c cons αs? τs vs ηs n hv htag
      exact ih hv htag
  | mutLoanRight ht _ ih | shrLoanRight ht _ ih =>
      intro T c cons αs? τs vs ηs n hv htag
      subst ht
      rw [constructorTag] at htag
      exact ih hv htag
  | resLoanDeadRight ht _ _ _ _ ih =>
      intro T c cons αs? τs vs ηs n hv htag
      subst ht
      rw [constructorTag] at htag
      exact ih hv (by rw [constructorTag]; exact htag)
  | bot ht _ | resBorrowRight ht _ _ =>
      intro T c cons αs? τs vs ηs n _ htag
      subst ht
      simp only [constructorTag, reduceCtorEq] at htag
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | symbolicElim hv
  | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro T c cons αs? τs vs ηs n hv'
      subst hv'
      cases hv

private theorem SharedSubtypeVT.adt_cons_index
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {T U : String} {c n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {σs fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.adt T c cons αs? τs vs ηs) (.cons U n σs fields)) :
    c = n :=
  h.adt_tag_index rfl (by rw [constructorTag])

private theorem SharedSubtypeVT.tag_index_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {m' : BC.ExtSubtypeMode} {U : String} {c n : Nat} {σs fields' : List BC.Value} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ → ∀ {π : Path},
      Env.WellFormedAndLive D Δ Γ Ω → EnvRead Ω π v → ExtModeLive Γ m → ExtModeLive Γ m' →
      τ.AdtSpine Γ → constructorTag D τ = some c →
      SharedSubtypeVT D Δ Γ m' v (.cons U n σs fields') → c = n := by
  intro Γ m v τ h
  induction h with
  | ifThenElseTrue hv _ _ _ _ | ifThenElseFalse hv _ _ _ _ =>
      intro π _ _ _ _ _ _ h'
      exact (h'.ite_not_adtCore hv trivial).elim
  | cons hv ht =>
      intro π _ _ _ _ _ htag h'
      subst hv ht
      rw [constructorTag] at htag
      cases htag
      exact h'.adt_cons_index
  | adt hv ht hT _ _ _ hn =>
      intro π _ _ _ _ _ htag h'
      subst hv ht
      simp only [constructorTag] at htag
      cases Option.some.inj (constructorTag_consAdt hT hn htag)
      exact h'.adt_cons_index
  | adtView hv ht _ hT _ _ _ hn =>
      intro π _ _ _ _ _ htag h'
      subst hv ht
      simp only [constructorTag] at htag
      cases Option.some.inj (constructorTag_consAdt hT hn htag)
      exact h'.adt_cons_index
  | ghost hv _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv
      exact ih hΩ (hr.append (.ghost rfl rfl (.base rfl rfl))) hlive hlive' hsp htag
        (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | activatedResLoanSkip hv _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv
      exact ih hΩ (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hlive hlive' hsp htag
        (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | activatedResLoan hv ht _ _ _ _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv ht
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [constructorTag] at htag
      exact ih hΩ (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hlive hlive'
        (by simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift]; exact hsp)
        (by rw [constructorTag]; exact htag)
        (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | activatedResBorrowSkip hv _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv
      exact ih hΩ (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hlive hlive' hsp
        htag (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | virtualMutLoanSkip hv _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv
      exact ih hΩ (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hlive hlive' hsp
        htag (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | fakeMutLoanSkip hv _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv
      exact ih hΩ (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hlive hlive' hsp
        htag (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | fakeMutLoan hv ht _ _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv ht
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [constructorTag] at htag
      exact ih hΩ (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hlive.strict hlive'
        hsp.2 htag (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec
          hlive' (hΩ.allLive_of_envRead hr) rfl)
  | fakeMutLoanExists hv ht _ _ _ ih =>
      intro π hΩ hr _ hlive' hsp htag h'
      subst hv ht
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [constructorTag] at htag
      exact ih hΩ (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (ExtModeLive.sharedStrict _) hlive' hsp.2 htag
        (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | botEnter hv _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv
      exact ih hΩ (hr.append (Read.bot rfl rfl (.base rfl rfl))) hlive hlive' hsp htag
        (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | shrLoanLeft hv _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv
      exact ih hΩ (hr.append (Read.shrLoan rfl rfl (.base rfl rfl))) hlive hlive' hsp htag
        (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | shrLoan hv ht _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst hv ht
      rw [constructorTag] at htag
      exact ih hΩ (hr.append (Read.shrLoan rfl rfl (.base rfl rfl))) hlive hlive' hsp htag
        (h'.cons_transparent hΩ.declsWf (hΩ.wellFormed_of_envRead hr).choose_spec hlive'
          (hΩ.allLive_of_envRead hr) rfl)
  | resLoan hv _ hb _ _ _ hs =>
      intro π hΩ hr hlive _ hsp _ _
      subst hv
      have hl := (hΩ.allLive_of_envRead hr).2.2.1
      have hd := hs.adtSpine_back hlive.2 hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact ((hd.1.leDead hb).not_live hl).elim
  | resLoanExists _ hmρ _ _ hb _ _ _ hs =>
      intro π _ _ hlive _ hsp _ _
      have hd := hs.adtSpine_back hlive.2 hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact (hlive.2 _ hmρ (hd.1.leDead hb)).elim
  | cyclicResLoan hv hb _ hs =>
      intro π hΩ hr hlive _ hsp _ _
      subst hv
      have hl := (hΩ.allLive_of_envRead hr).1
      have hd := hs.adtSpine_back hlive.2 hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact ((hd.1.leDead hb).not_live hl).elim
  | cyclicResLoanExists _ hmρ hb _ hs =>
      intro π _ _ hlive _ hsp _ _
      have hd := hs.adtSpine_back hlive.2 hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact (hlive.2 _ hmρ (hd.1.leDead hb)).elim
  | resBorrow _ _ _ _ _ hs | resBorrowExists _ _ _ _ _ _ hs =>
      intro π _ _ hlive _ hsp _ _
      have hd := hs.adtSpine_back hlive.2 hsp
      simp [BC.Value.AdtSpine] at hd
  | mutLoan hv hle _ hs | virtualMutLoan hv hle _ hs =>
      intro π hΩ hr hlive _ hsp _ _
      subst hv
      have hd := hs.adtSpine_back hlive.2 hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le (hΩ.allLive_of_envRead hr).1 hle hd.1).elim
  | mutLoanExists _ hmρ hle _ hs | virtualMutLoanExists _ hmρ hle _ hs =>
      intro π _ _ hlive _ hsp _ _
      have hd := hs.adtSpine_back hlive.2 hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact (hlive.2 _ hmρ (hd.1.leDead hle)).elim
  | cyclicMutLoan hv hm hs =>
      intro π hΩ hr _ hlive' _ htag h'
      subst hv
      have hD := hΩ.declsWf
      obtain ⟨τ_view, hm', hs'⟩ := h'.cml_cons_future
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, child, hb, htype⟩ := hΩ.cmlToCmb hr
      have hc := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hc hΩ.declsWf
      have hbase := hΩ.toWellFormed.cml_payload_view hr hb hm
      have hbase' := hΩ.toWellFormed.cml_payload_view hr hb hm'
      have ht := Pin.induction_back (fun x => constructorTag D x = some c) hs htag
        (fun _ _ _ _ _ _ _ _ hab hb => constructorTag_ext hab c hb)
      rw [constructorTag] at ht
      have hleft := constructorTag_shared hbase hΩ.declsWf hw.toBC_V c ht
      have hright := constructorTag_shared hbase' hΩ.declsWf hw.toBC_V n hs'
      exact Option.some.inj (hleft.symm.trans hright)
  | existsSubsume _ _ hs ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      exact ih hΩ hr hlive hlive' (hs.adtSpine_back hlive.2 hsp) (constructorTag_ext hs c htag) h'
  | lower hmρ hle _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      exact ih hΩ hr ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hlive.2 _ hmρ (hd.leDead hle)⟩ hlive' hsp htag h'
  | mutLoanRight ht _ ih =>
      intro π hΩ hr _ hlive' hsp htag h'
      subst ht
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [constructorTag] at htag
      rw [LftCtx.kill_eq_of_dead hsp.1] at ih
      exact ih hΩ hr (ExtModeLive.sharedStrict _) hlive' hsp.2 htag h'
  | shrLoanRight ht _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst ht
      rw [constructorTag] at htag
      exact ih hΩ hr hlive hlive' hsp htag h'
  | resLoanDeadRight ht _ _ _ _ ih =>
      intro π hΩ hr hlive hlive' hsp htag h'
      subst ht
      rw [constructorTag] at htag
      exact ih hΩ hr hlive hlive' hsp (by rw [constructorTag]; exact htag) h'
  | lit _ ht | symbolicElim _ ht | symbolicSubtype _ ht | var _ ht | tuple _ ht
  | mutBorrow _ ht | mutBorrowExists _ ht | cyclicMutBorrow _ ht | cyclicMutBorrowExists _ ht
  | deadMutBorrow _ ht | deadMutBorrowExists _ ht | shrBorrow _ ht | deadShrBorrow _ ht
  | box _ ht | botBot _ ht | fnPtr _ ht | cyclicResBorrow _ ht | cyclicResBorrowExists _ ht
  | activatedResBorrow _ ht =>
      intro π _ _ _ _ _ htag _
      subst ht
      simp only [constructorTag, reduceCtorEq] at htag
  | bot ht _ | resBorrowRight ht _ _ =>
      intro π _ _ _ _ _ htag _
      subst ht
      simp only [constructorTag, reduceCtorEq] at htag

/-- Two supported constructor views of the same actual value have the same
    index. At a cyclic loan, both observations have the actual retained image
    as a shared lower bound; no equality of their selected futures is used.
    In a mode `shared-exists(ρ^?)` the bound `ρ^?` must not be dead: a loan head
    is seen through only once dead, and the `-Exists` loan rules bound that head
    from below by `ρ^?` only. -/
theorem SharedSubtypeVT.cons_index_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m m' : BC.ExtSubtypeMode} {Ω : Env}
    {π : Path} {v : Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Value}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω π v)
    (hlive : ExtModeLive Γ m)
    (hlive' : ExtModeLive Γ m')
    (h : SharedSubtypeVT D Δ Γ m v (.cons T c τs fields))
    (h' : SharedSubtypeVT D Δ Γ m' v (.cons U n σs fields')) : c = n :=
  h.tag_index_eq hΩ hr hlive hlive' trivial (by rw [constructorTag]) h'

end BorrowCheck.LLBCA

end
