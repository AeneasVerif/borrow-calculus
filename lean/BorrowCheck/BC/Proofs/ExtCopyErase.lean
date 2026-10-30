module

public import BorrowCheck.BC.Proofs.ExtCopy
public import BorrowCheck.BC.Proofs.ExtUnseal
public import BorrowCheck.BC.Proofs.ExtForgetBackward
public import BorrowCheck.BC.Proofs.ExtModes

@[expose] public section

/-!
# Extended subtyping towards a relaxed-copyable type binds nothing

An extended subtyping step `Γ, Α, regular ⊢^∃ τ ≤ τ'` whose target is relaxed-copyable
(`Value.CopyableD`) needs no bindable lifetime, no consumed lifetime and no enclosing shared
loan once both sides are read through their *copy skeleton* `Value.copyErase` (shared loans
erased, a reserved loan read as the mutable loan of its future type):
`ExtSubtype.copyErase` gives `ext(Γ.ctx), Α', regular ⊢^∃ copyErase(τ) ≤ copyErase(τ')` for
every `Α'`. The rules that bind (ExtSubtype-Cons-Adt / -Adt-Struct, ExtSubtype-Bot through
ExtForgettable-Cons-Exists) have a target which is not relaxed-copyable; below a shared borrow
or a function pointer the premises are sealed (`ExtSubtype.unseal`); ExtSubtype-ReservedLoan
compares the current types in the unsealed context, which the skeleton forgets; and
ExtSubtype-MutableLoan-Right towards a dead loan is replayed as ExtSubtype-MutableLoan-Same.

The skeleton of a `Copy` output is the output itself (`Copy.eq_copyErase`), and a copyable
type lies above its skeleton (`Copyable.copyErase_le`). Proof-only.
-/

namespace BorrowCheck.BC

mutual

/-- The *copy skeleton* of a type: shared loans are erased, a reserved loan is read as the
    mutable loan of its future type, and the other constructors are kept (recursively below
    tuples, mutable loans and conditionals). Proof-only. -/
def Value.copyErase : Value → Value
  | .lit τ_lit => .lit τ_lit
  | .var a => .var a
  | .tuple τs => .tuple (Values.copyErase τs)
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p τ_c
  | .shrBorrow α τ => .shrBorrow α τ
  | .mutLoan α τ => .mutLoan α τ.copyErase
  | .shrLoan _ τ => τ.copyErase
  | .resBorrow α τ_p β τ_f => .resBorrow α τ_p β τ_f
  | .resLoan _ _ _ β τ_f => .mutLoan β τ_f.copyErase
  | .box τ => .box τ
  | .adt T αs τs => .adt T αs τs
  | .cons T n τs υs => .cons T n τs υs
  | .bot τ => .bot τ
  | .fnPtr n C τs τ => .fnPtr n C τs τ
  | .symbolic s τ_lit => .symbolic s τ_lit
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.copyErase τ₁.copyErase

/-- The pointwise extension of `Value.copyErase`. -/
def Values.copyErase : List Value → List Value
  | [] => []
  | τ :: τs => τ.copyErase :: Values.copyErase τs

end

theorem Values.copyErase_eq_map : ∀ τs : List Value, Values.copyErase τs = τs.map Value.copyErase
  | [] => rfl
  | τ :: τs => by
    simp only [Values.copyErase, List.map_cons, Values.copyErase_eq_map τs]

/-- No lifetime of `ext(Γ.ctx)` is outside those of `Γ`. -/
theorem ExtLftCtx.lifetimes_ext_ctx_subset (Γ : ExtLftCtx) :
    (ExtLftCtx.ext Γ.ctx).lifetimes ⊆ Γ.lifetimes := by
  intro x hx
  simp only [ExtLftCtx.lifetimes, ExtLftCtx.ext, Finset.union_empty] at hx
  exact Finset.mem_union_left _ hx

/-- **Extended subtyping towards a relaxed-copyable type, read on copy skeletons, binds
    nothing**: a regular-mode step in any extended context whose target is relaxed-copyable
    holds between the copy skeletons in `ext(Γ.ctx)`, at every enclosing set `Α'`. -/
theorem ExtSubtype.copyErase {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {μ τ : Value} (h : ExtSubtype D Δ Γ Α m μ τ) :
    m = .regular → τ.CopyableD Γ.ctx Δ' → ∀ Α' : LftSet,
      ExtSubtype D Δ (.ext Γ.ctx) Α' .regular μ.copyErase τ.copyErase := by
  apply ExtSubtype.recSV
    (motive_1 := fun Γ _ m₀ μ τ _ => m₀ = .regular → τ.CopyableD Γ.ctx Δ' →
      ∀ Α' : LftSet, ExtSubtype D Δ (.ext Γ.ctx) Α' .regular μ.copyErase τ.copyErase)
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _
    subst he₀ he₁
    exact .refl rfl rfl (ExtLftCtx.noForbidden_ext _ _)
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    exact .literalValue rfl rfl
  case transRule =>
    intro _ _ _ _ _ _ _ h₁₂ ih₀ ih₁ hm hc Α'
    subst hm
    have hmid := h₁₂.copyableD (Δ' := Δ') (fun _ => nofun)
      (fun _ hd => LftCtx.kill_eq_of_dead hd) hc
    exact ExtSubtype.trans_plain ⟨rfl, rfl⟩ (ih₀ rfl hmid Α') (ih₁ rfl hc Α')
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ hsub _ hm _ _
    subst he₀ he₁ hm
    refine .shrBorrow rfl rfl hlft
      ⟨ExtLftCtx.notForbidden_ext _ _, ExtLftCtx.notForbidden_ext _ _⟩ ?_
    rw [ExtLftCtx.seal_ext]
    exact hsub.unseal
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ih hm hc Α'
    subst he₀ he₁ hm
    refine .mutLoan rfl rfl hlft
      ⟨ExtLftCtx.notForbidden_ext _ _, ExtLftCtx.notForbidden_ext _ _⟩ ?_
    rw [ExtLftCtx.seal_ext]
    exact ih rfl hc.2 Α'
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hβ _ _ _ _ _ _ ihf hm hc Α'
    subst he₀ he₁ hm
    refine .mutLoan rfl rfl hβ
      ⟨ExtLftCtx.notForbidden_ext _ _, ExtLftCtx.notForbidden_ext _ _⟩ ?_
    rw [ExtLftCtx.seal_ext]
    exact ihf rfl hc.2 Α'
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hβ _ _ _ _ ihf hm hc Α'
    subst he₀ he₁ hm
    refine .mutLoan rfl rfl hβ
      ⟨ExtLftCtx.notForbidden_ext _ _, ExtLftCtx.notForbidden_ext _ _⟩ ?_
    rw [ExtLftCtx.seal_ext]
    exact ihf rfl hc.2 Α'
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _
    subst he₀ he₁
    exact .refl rfl rfl (ExtLftCtx.noForbidden_ext _ _)
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hc Α'
    subst he₀ he₁
    exact ih hm hc.2 Α'
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih hm hc Α'
    subst he₀ he₁
    exact ih hm hc Α'
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hm hc Α'
    subst he₀ he₁ hm
    exact .mutLoanDeadLeft rfl rfl nofun hdead (ih rfl hc Α')
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hc Α'
    subst he₀ he₁
    exact ih hm hc Α'
  case mutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ _ _ ih hm hc Α'
    subst he₀ he₁ hm
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    have hctx : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hd
    rw [hctx] at ih
    refine .mutLoanSame rfl rfl (ExtLftCtx.notForbidden_ext _ _) ?_
    rw [ExtLftCtx.seal_ext]
    exact ih rfl hcτ Α'
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hc Α'
    subst he₀ he₁ hm
    refine .mutLoanSame rfl rfl (ExtLftCtx.notForbidden_ext _ _) ?_
    rw [ExtLftCtx.seal_ext]
    exact ih rfl hc.2 Α'
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hc Α'
    subst he₀ he₁
    exact ih hm hc.2 Α'
  case tuple =>
    intro Γ _ _ _ _ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hm hc Α'
    subst he₀ he₁
    simp only [Value.copyErase, Values.copyErase_eq_map]
    refine .tuple rfl rfl (by simpa using hlen) (ExtLftCtx.split_replicate rfl (τs.map Value.copyErase).length)
      (by simp) (fun i hi => ?_)
    have hi' : i < τs.length := by simpa using hi
    have hctx : Γs[i].ctx = Γ.ctx := hsplit.1 ⟨i, by omega⟩
    have ihi := ih i hi'
    rw [hctx] at ihi
    rw [List.getElem_replicate, List.getElem_map, List.getElem_map]
    exact ihi hm (Values.CopyableD_get hc i (by omega)) Α'
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc _
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ₁ hv₀ hv₁ hlen hfr
      hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ _ _ _
    subst hΓ₁ hΓ₂ hΓ₃
    have hS : Γ.seal.Unseal (ExtLftCtx.ext Γ.ctx).seal :=
      ⟨Ctx.Le.refl _, Ctx.Le.refl _, rfl, by
        simp [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.ext]⟩
    have hE₁ : (Γ.seal.freshBelow γ).Unseal ((ExtLftCtx.ext Γ.ctx).seal.freshBelow γ) :=
      hS.freshBelow γ
    have hβs : ∀ β ∈ βs, β ∉ (Γ.seal.freshBelow γ).ctx.live := by
      intro β hβ hl
      have hmem : β ∈ βs.toFinset ∩ ((Γ.seal.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
          τ'_fn.allLifetimes) := by
        refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, ?_⟩
        simp only [Finset.mem_union, ExtLftCtx.lifetimes, LftCtx.lifetimes_eq_live]
        exact Or.inl (Or.inl (Or.inl hl))
      rw [hfr.2.2] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    have hE₂ := hE₁.extend hβs (LftVarConstraint.openFree (βs.map some) C')
    have hE₃ := hE₂.freshBelow δ
    refine .fnPtr (ExtLftCtx.noForbidden_ext _ _) (ExtLftCtx.noForbidden_ext _ _) ?_ rfl
      hv₀ hv₁ hlen ?_ hC' rfl ?_ rfl hιlen
      (fun ι hι => hE₃.lftLive (hιlive ι hι)) hC (fun c hc => hE₃.lftLe (hsat c hc))
      (fun k hk => ExtSubtype.unseal_all.1 (hargs k hk) _ hE₃)
      (ExtSubtype.unseal_all.1 hret _ hE₃)
    · exact fun hm => hγ (Finset.union_subset_union
        (Finset.union_subset_union (ExtLftCtx.lifetimes_ext_ctx_subset Γ) subset_rfl)
        subset_rfl hm)
    · exact ⟨hfr.1, hfr.2.1, ExtLftCtx.Equiv.inter_eq_empty_of_subset hfr.2.2
        (Finset.union_subset_union (Finset.union_subset_union hE₁.lifetimes_subset subset_rfl)
          subset_rfl)⟩
    · exact fun hm => hδ (Finset.union_subset_union
        (Finset.union_subset_union hE₂.lifetimes_subset subset_rfl) subset_rfl hm)
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hm _ _
    subst he₀ he₁ hm
    exact .symbolicElim rfl rfl nofun
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm _ Α'
    subst he₀ he₁ hm
    exact .symbolicSubtype rfl rfl nofun (ih rfl trivial Α')
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hm hc Α'
    subst he₀ he₁
    exact .ifThenElse rfl rfl (ih₀ hm hc.1 Α') (ih₁ hm hc.2 Α')
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ hm _ _
    exact (ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) hsh).elim
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ _ hsh _ hm _ _
    exact (ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) hsh).elim
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ hm _ _
    exact (ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) hsh).elim
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ hm _ _
    exact (ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) hsh).elim
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ hm _ _
    exact (ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) hsh).elim
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm _ _
    subst hm
    cases hmρ
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ hm _ _
    subst hm
    cases hmρ
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm _ _
    subst hm
    cases hmρ
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm _ _
    subst hm
    cases hmρ
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm _ _
    subst hm
    cases hmρ
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _
    subst hm
    cases hmρ
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

/-- **The skeleton of a copy is the copy**: `Copy` outputs are their own copy skeletons of
    the copied type. -/
theorem Copy.eq_copyErase {Δ : TyVarCtx} {μ μ' : Value} (h : Copy Δ μ μ') :
    μ' = μ.copyErase := by
  induction h with
  | lit hv hv' =>
      subst hv hv'
      rfl
  | var hv hv' _ =>
      subst hv hv'
      rfl
  | shrBorrow hv hv' =>
      subst hv hv'
      rfl
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      simp only [Value.copyErase, Values.copyErase_eq_map, Value.tuple.injEq]
      refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
      rw [List.getElem_map]
      exact ih i (by omega)
  | shrLoan hv _ ih =>
      subst hv
      exact ih
  | symbolic hv hv' =>
      subst hv hv'
      rfl
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      rw [ih₀, ih₁]
      rfl
  | fnPtr hv hv' =>
      subst hv hv'
      rfl

/-- **A copyable type lies above its copy skeleton** (ExtSubtype-SharedLoan-Right restores
    the erased shared loans). -/
theorem Copyable.copyErase_le {D : DeclCtx} {Δ Δc : TyVarCtx} {Γ₀ : LftCtx} {τ : Value}
    (h : Copyable Δc τ) :
    ∀ Α : LftSet, ExtSubtype D Δ (.ext Γ₀) Α .regular τ.copyErase τ := by
  induction h with
  | lit hv =>
      subst hv
      exact fun _ => ExtSubtype.refl_ext _
  | var hv _ =>
      subst hv
      exact fun _ => ExtSubtype.refl_ext _
  | shrBorrow hv =>
      subst hv
      exact fun _ => ExtSubtype.refl_ext _
  | @tuple _ τs hv _ ih =>
      subst hv
      intro Α
      simp only [Value.copyErase, Values.copyErase_eq_map]
      refine .tuple rfl rfl (by simp)
        (ExtLftCtx.split_replicate rfl (τs.map Value.copyErase).length) (by simp)
        (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      rw [List.getElem_replicate, List.getElem_map]
      exact ih i hi' Α
  | @shrLoan _ α _ hv _ ih =>
      subst hv
      intro Α
      refine .shrLoanRight rfl rfl (ExtLftCtx.notForbidden_ext _ _) ?_
      rw [ExtLftCtx.restrict_ext]
      exact ih (insert α Α)
  | symbolic hv =>
      subst hv
      exact fun _ => ExtSubtype.refl_ext _
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      exact fun Α => .ifThenElse rfl rfl (ih₀ Α) (ih₁ Α)
  | fnPtr hv =>
      subst hv
      exact fun _ => ExtSubtype.refl_ext _

end BorrowCheck.BC

end
