/-
  BorrowCheck.LLBCA.Proofs.SymbolFactsExtend — proof-only facts about growing the
  symbol facts: resolved shared comparisons, LLBCα shared subtyping and value
  well-formedness survive any extension that keeps every known guard.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Resolving by `S` first is absorbed by any `S'` that knows every guard `S`
    knows. -/
theorem SymbolFacts.resolve_resolve_of_guard {S S' : SymbolFacts}
    (hext : ∀ s b, S.guard s = some b → S'.guard s = some b) (τ : BC.Value) :
    S'.resolve (S.resolve τ) = S'.resolve τ := by
  apply BC.Value.rec
    (motive_1 := fun τ => S'.resolve (S.resolve τ) = S'.resolve τ)
    (motive_2 := fun vs =>
      (vs.map (SymbolFacts.resolve S)).map (SymbolFacts.resolve S') =
        vs.map (SymbolFacts.resolve S'))
    (t := τ)
  case lit => intro l; simp only [SymbolFacts.resolve]
  case var => intro a; simp only [SymbolFacts.resolve]
  case tuple =>
    intro vs ih
    simp only [SymbolFacts.resolve]
    rw [ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [SymbolFacts.resolve]
    rw [ihp, ihc]
  case shrBorrow =>
    intro α v ih
    simp only [SymbolFacts.resolve]
    rw [ih]
  case mutLoan =>
    intro α v ih
    simp only [SymbolFacts.resolve]
    rw [ih]
  case shrLoan =>
    intro α v ih
    simp only [SymbolFacts.resolve]
    rw [ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [SymbolFacts.resolve]
    rw [ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [SymbolFacts.resolve]
    rw [ihp, ihc, ihf]
  case box =>
    intro v ih
    simp only [SymbolFacts.resolve]
    rw [ih]
  case adt =>
    intro T αs vs ih
    simp only [SymbolFacts.resolve]
    rw [ih]
  case cons =>
    intro T n τs υs _ ihυ
    simp only [SymbolFacts.resolve]
    rw [ihυ]
  case bot => intro v _; simp only [SymbolFacts.resolve]
  case symbolic => intro s l; simp only [SymbolFacts.resolve]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    cases hg : S.guard s with
    | none =>
        cases hg' : S'.guard s with
        | none => simp only [SymbolFacts.resolve, hg, hg', ih₀, ih₁]
        | some b =>
            cases b with
            | true => simp only [SymbolFacts.resolve, hg, hg', ih₀]
            | false => simp only [SymbolFacts.resolve, hg, hg', ih₁]
    | some b =>
        have hg' := hext s b hg
        cases b with
        | true => simp only [SymbolFacts.resolve, hg, hg', ih₀]
        | false => simp only [SymbolFacts.resolve, hg, hg', ih₁]
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons]
    rw [ih, iht]

/-- A fresh insertion keeps every recorded lookup. -/
theorem SymbolFacts.lookup_insert_of_not_mem {S : SymbolFacts} {t : BC.SymbolId}
    {l : BC.Literal.Val} (ht : t ∉ S.dom) {s : BC.SymbolId} {l' : BC.Literal.Val}
    (h : S.lookup s = some l') : (S.insert t l).lookup s = some l' := by
  have hne : s ≠ t := by
    rintro rfl
    exact ht (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some h))
  rw [Finmap.lookup_insert_of_ne _ hne, h]

/-- A fresh insertion keeps every known guard. -/
theorem SymbolFacts.guard_insert_of_not_mem {S : SymbolFacts} {t : BC.SymbolId}
    {l : BC.Literal.Val} (ht : t ∉ S.dom) {s : BC.SymbolId} {b : Bool}
    (h : S.guard s = some b) : SymbolFacts.guard (S.insert t l) s = some b := by
  unfold SymbolFacts.guard at h ⊢
  cases hl : S.lookup s with
  | none => rw [hl] at h; cases h
  | some l' =>
      rw [SymbolFacts.lookup_insert_of_not_mem ht hl]
      rw [hl] at h
      exact h

/-- A resolved shared comparison into a well-formed target survives an
    extension of the symbol facts that keeps every known guard. -/
theorem ResolvedSharedSubtype.extend (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {S S' : SymbolFacts}
    (hext : ∀ s b, S.guard s = some b → S'.guard s = some b)
    {τ τ' : BC.Value} (h : ResolvedSharedSubtype D Δ Γ S τ τ')
    (hw : τ'.WellFormed D Δ) : ResolvedSharedSubtype D Δ Γ S' τ τ' := by
  have h' := ResolvedSharedSubtype.of_sharedSubtype_target hD (S := S') h
    (S.wellFormed_resolve hD hw)
  unfold ResolvedSharedSubtype at h' ⊢
  rwa [SymbolFacts.resolve_resolve_of_guard hext,
    SymbolFacts.resolve_resolve_of_guard hext] at h'

/-- LLBCα shared subtyping out of a well-formed value survives an extension of
    the symbol facts that keeps every known guard. The value's well-formedness
    supplies (via `SharedSubtypeVT.wellFormed`) the target well-formedness that
    `ResolvedSharedSubtype.extend` needs at every resolved comparison. -/
theorem SharedSubtypeVT.extendFacts (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {S S' : SymbolFacts} {Αwf : BC.LftSet} {allowDead : Bool}
    (hext : ∀ s b, S.guard s = some b → S'.guard s = some b)
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ S v τ)
    (hwfv : v.WellFormed D Δ Γwf S Αwf allowDead) : SharedSubtypeVT D Δ Γ S' v τ := by
  revert hwfv
  induction h generalizing Γwf Αwf allowDead with
  | lit hv hτ hs =>
      intro _
      exact .lit hv hτ (by simpa only [ResolvedSharedSubtype, SymbolFacts.resolve] using hs)
  | symbolicElim hv hτ hs ih =>
      intro _
      subst hv
      exact .symbolicElim rfl hτ (ih hext (Γwf := Γwf) (Αwf := Αwf) (allowDead := allowDead)
        (by simp only [Value.WellFormed]))
  | symbolicSubtype hv hτ hs ih =>
      intro _
      subst hv
      exact .symbolicSubtype rfl hτ (ih hext (Γwf := Γwf) (Αwf := Αwf) (allowDead := allowDead)
        (by simp only [Value.WellFormed]))
  | ifThenElseTrue hv hτ hs ht hwf ih =>
      intro hwfv
      subst hv hτ
      have hw := BC.Value.WellFormed.ifThenElse_iff.mp hwf
      exact .ifThenElseTrue rfl rfl (ih hext hwfv.1) (ht.extend hD hext hw.2.2) hwf
  | ifThenElseFalse hv hτ ht hs hwf ih =>
      intro hwfv
      subst hv hτ
      have hw := BC.Value.WellFormed.ifThenElse_iff.mp hwf
      exact .ifThenElseFalse rfl rfl (ht.extend hD hext hw.2.1) (ih hext hwfv.1) hwf
  | ifThenElseElim hv hs ht ih =>
      intro hwfv
      subst hv
      exact .ifThenElseElim rfl (ih hext hwfv.1)
        (ht.extend hD hext (hs.wellFormed hD hwfv.1))
  | ifThenElseKnownElim hv hg hs ih =>
      intro hwfv
      subst hv
      exact .ifThenElseKnownElim rfl (hext _ _ hg) (ih hext hwfv.1)
  | ifThenElseKnownIntroTrue hτ hg hs hc hwf ih =>
      intro hwfv
      exact .ifThenElseKnownIntroTrue hτ (hext _ _ hg) (ih hext hwfv) hc hwf
  | ifThenElseKnownIntroFalse hτ hg hs hc hwf ih =>
      intro hwfv
      exact .ifThenElseKnownIntroFalse hτ (hext _ _ hg) (ih hext hwfv) hc hwf
  | var hv hτ hcontains =>
      intro _
      exact .var hv hτ hcontains
  | tuple hv hτ hlen _ ih =>
      intro hwfv
      subst hv
      exact .tuple rfl hτ hlen
        (fun i hi => ih i hi hext (Values.WellFormed.get hwfv _ hi))
  | mutBorrow hv hτ hα hcompat _ ih =>
      intro hwfv
      subst hv
      exact .mutBorrow rfl hτ hα hcompat (ih hext hwfv.2.2.1)
  | cyclicMutBorrow hv hτ hα hpromise hcurrent hwf =>
      intro _
      subst hτ
      have hw := hwf
      simp only [BC.Value.WellFormed] at hw
      exact .cyclicMutBorrow hv rfl hα hpromise (hcurrent.extend hD hext hw.2.2) hwf
  | deadMutBorrow hv hτ hα hpromise hcurrent hwf =>
      intro _
      subst hτ
      have hw := hwf
      simp only [BC.Value.WellFormed] at hw
      exact .deadMutBorrow hv rfl hα hpromise (hcurrent.extend hD hext hw.2.2) hwf
  | deadMutBorrowSkip hv _ ih =>
      intro hwfv
      subst hv
      exact .deadMutBorrowSkip rfl (ih hext hwfv.2.2.2.2.1)
  | shrBorrow hv hτ hα hshared hwf =>
      intro _
      subst hτ
      have hw := hwf
      simp only [BC.Value.WellFormed] at hw
      exact .shrBorrow hv rfl hα (hshared.extend hD hext hw) hwf
  | deadShrBorrow hv hτ hα hshared hwf =>
      intro _
      subst hτ
      have hw := hwf
      simp only [BC.Value.WellFormed] at hw
      exact .deadShrBorrow hv rfl hα (hshared.extend hD hext hw) hwf
  | deadShrBorrowSkip hv _ ih =>
      intro hwfv
      subst hv
      exact .deadShrBorrowSkip rfl (ih hext hwfv.2.2.2.1)
  | mutLoan hv hα hmem hshared hwf =>
      intro _
      exact .mutLoan hv hα hmem (hshared.extend hD hext hwf) hwf
  | cyclicMutLoan hv hmem hshared hwf =>
      intro _
      exact .cyclicMutLoan hv hmem (hshared.extend hD hext hwf) hwf
  | resLoan hv ha hb hp hi hmem hs hwf ih =>
      intro hwfv
      subst hv
      exact .resLoan rfl ha hb hp (ih hext hwfv.2.2.2.1) hmem (hs.extend hD hext hwf) hwf
  | resBorrow hv ha hb hmem hf hs hwf =>
      intro _
      exact .resBorrow hv ha hb hmem hf (hs.extend hD hext hwf) hwf
  | cyclicResLoan hv hb hmem hs hwf =>
      intro _
      exact .cyclicResLoan hv hb hmem (hs.extend hD hext hwf) hwf
  | cyclicResBorrow hv ht hb hmem hf hc hwf =>
      intro _
      subst ht
      have hw := hwf
      simp only [BC.Value.WellFormed] at hw
      exact .cyclicResBorrow hv rfl hb hmem hf (hc.extend hD hext hw.2.2) hwf
  | activatedResLoan hv ht hd hp hc hwf hi ih =>
      intro hwfv
      subst hv ht
      have hw := hwf
      simp only [BC.Value.WellFormed] at hw
      exact .activatedResLoan rfl rfl hd hp (hc.extend hD hext hw.2.2.2.1) hwf
        (ih hext hwfv.2.2.1)
  | activatedResBorrow hv ht hi ih =>
      intro hwfv
      subst hv
      exact .activatedResBorrow rfl ht (ih hext hwfv.2.1)
  | activatedResLoanSkip hv hi ih =>
      intro hwfv
      subst hv
      exact .activatedResLoanSkip rfl (ih hext hwfv.2.2.1)
  | activatedResBorrowSkip hv hi ih =>
      intro hwfv
      subst hv
      exact .activatedResBorrowSkip rfl (ih hext hwfv.2.1)
  | virtualMutLoan hv hα hmem hshared hwf =>
      intro _
      exact .virtualMutLoan hv hα hmem (hshared.extend hD hext hwf) hwf
  | fakeMutLoan hv hτ hα _ ih =>
      intro hwfv
      subst hv
      exact .fakeMutLoan rfl hτ hα (ih hext hwfv)
  | virtualMutLoanSkip hv _ ih =>
      intro hwfv
      subst hv
      exact .virtualMutLoanSkip rfl (ih hext hwfv.1)
  | fakeMutLoanSkip hv _ ih =>
      intro hwfv
      subst hv
      exact .fakeMutLoanSkip rfl (ih hext hwfv)
  | shrLoan hv hτ _ ih =>
      intro hwfv
      subst hv
      exact .shrLoan rfl hτ (ih hext hwfv.2)
  | box hv hτ _ ih =>
      intro hwfv
      subst hv
      exact .box rfl hτ (ih hext hwfv)
  | botBot hv hτ hcompat =>
      intro _
      exact .botBot hv hτ hcompat
  | botEnter hv _ ih =>
      intro hwfv
      subst hv
      exact .botEnter rfl (ih hext hwfv.2.2.1)
  | bot hτ hcompat =>
      intro _
      exact .bot hτ hcompat
  | shrLoanLeft hv _ ih =>
      intro hwfv
      subst hv
      exact .shrLoanLeft rfl (ih hext hwfv.2)
  | mutLoanRight hτ _ ih =>
      intro hwfv
      exact .mutLoanRight hτ (ih hext hwfv)
  | shrLoanRight hτ _ ih =>
      intro hwfv
      exact .shrLoanRight hτ (ih hext hwfv)
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro _
      exact .mutBorrowDeadRight hτ hdead hcompat
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro _
      exact .shrBorrowDeadRight hτ hdead hcompat
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro hwfv
      exact .resLoanDeadRight hτ hdead hpc hcf (ih hext hwfv)
  | resBorrowDeadRight hτ hinner ih =>
      intro hwfv
      exact .resBorrowDeadRight hτ (ih hext hwfv)
  | adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      intro hwfv
      subst hv
      obtain ⟨_, hvs, _⟩ := hwfv
      exact .adt rfl hτ hd hlenα hlenτ hcompat hm hfield hlen
        (fun k hk hk' => ih k hk hk' hext (Values.WellFormed.get hvs _ hk))
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      intro hwfv
      subst hv
      obtain ⟨_, hvs, _⟩ := hwfv
      exact .cons rfl hτ hlenτ hcompat hlen
        (fun k hk => ih k hk hext (Values.WellFormed.get hvs _ hk))

/-- Value well-formedness survives an extension of the symbol facts that keeps
    every known guard: its only use of the facts is the resolved comparison of a
    shared borrow, whose target is recorded well formed. -/
theorem Value.WellFormed.extendFacts (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {S S' : SymbolFacts} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hext : ∀ s b, S.guard s = some b → S'.guard s = some b)
    (hwf : v.WellFormed D Δ Γ S Α allowDead) :
    v.WellFormed D Δ Γ S' Α allowDead := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ S Α allowDead →
      sizeOf v < n → v.WellFormed D Δ Γ S' Α allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hwf hsize
        omega
    | succ n ih =>
        intro v Α allowDead hwf hsize
        have listKey : ∀ {Α : BC.LftSet} {allowDead : Bool} (vs : List Value),
            Values.WellFormed D Δ Γ S Α vs allowDead →
            sizeOf vs < n + 1 →
            Values.WellFormed D Δ Γ S' Α vs allowDead := by
          intro Α allowDead vs
          induction vs with
          | nil =>
              intro _ _
              trivial
          | cons v vs ihTail =>
              intro hwf hsize
              exact ⟨ih hwf.1 (by simp at hsize; omega),
                ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
        cases v with
        | lit q lv => trivial
        | ifThenElse s b v τ =>
            exact ⟨ih hwf.1 (by simp at hsize; omega), hwf.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup, ih hwfInner (by simp at hsize; omega),
              htype, hvalueFrozen, hwfτ, hforget⟩
        | tuple vs =>
            exact listKey vs hwf (by simp at hsize ⊢; omega)
        | mutLoan _ _ _ _ _ _ => exact hwf
        | mutBorrow _ _ _ _ v =>
            exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, ih hc (by simp at hsize; omega), hcp, hpf, hs, hh, hvis,
              hp, hf, hts⟩
        | resBorrow => exact hwf
        | activatedResLoan =>
            exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hwf.2.1 (by simp at hsize; omega), hwf.2.2⟩
        | cyclicResLoan =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              ih hwf.2.2.2.1 (by simp at hsize; omega), hwf.2.2.2.2⟩
        | cyclicResBorrow => exact hwf
        | deadMutBorrow _ _ _ vopt =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
                  ih hwf.2.2.2.2.1 (by simp at hsize; omega), hwf.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ => exact hwf
        | cyclicMutBorrow _ _ _ _ v =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              ih hwf.2.2.2.1 (by simp at hsize; omega), hwf.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hwf.1 (by simp at hsize; omega), hwf.2⟩
        | fakeMutLoan α v =>
            exact ih (v := v) hwf (by simp at hsize; omega)
        | shrLoan vis ℓ α v =>
            exact ⟨hwf.1, ih hwf.2 (by simp at hsize; omega)⟩
        | shrBorrow _ _ _ _ _ _ =>
            exact ⟨hwf.1, hwf.2.1.extend hD hext hwf.2.2.2, hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ vopt =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
                  ih hwf.2.2.2.1 (by simp at hsize; omega), hwf.2.2.2.2⟩
        | box v =>
            exact ih (v := v) hwf (by simp at hsize; omega)
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            exact ⟨hwf.1, listKey vs hwf.2.1 (by simp at hsize ⊢; omega), hwf.2.2⟩
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

end
