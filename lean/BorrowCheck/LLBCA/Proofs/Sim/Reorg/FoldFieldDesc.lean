module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLoanSpineCore250
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV

/-!
# The field descent along a loan path of the source (#15, round 32)

`reports/bc3-inv-fold15.md` §2.1. A trans-free subtyping `σ ≤ τ` whose source `σ` follows a path
`P` through structural heads, mutable and shared loans and if-then-else branches
(`BC.Ty.LoanAtFP`) to a node `u` is inverted node by node, the target arbitrary:

* at the source's node, its congruence (Subtype-Box, -Tuple, -Cons, -MutableBorrow,
  -MutableLoan, -SharedLoan, -IfThenElse; Subtype-Refl; Subtype-Cons-Adt into the instantiated
  field type) descends to the child;
* the source peels (Subtype-MutableLoan-Dead-Left, -SharedLoan-Dead-Left,
  -SharedLoan-Subsumed) descend into the loan's content against the same target;
* the target peels (Subtype-MutableLoan-Right, -RightForget at a dead region,
  -SharedLoan-Right, -ReservedLoan-Right, -ReservedBorrow-Right) keep the source;
* Subtype-Bot and Subtype-MutableLoan-RightForget at a region not dead end the descent
  (`BC.SubtypeTF.ArlPreJ`).

The outcome (`BC.SubtypeTF.FieldDescRes_fwv`) is `u` reached, or a node judgement at a prefix,
each with the rebuild of the subtyping for any replacement of the node (`BC.Ty.LoanReplaceFP`).
No index bookkeeping is kept: the self-typed WRAP-V-F (`Env.FoldWrapVStep.of_selfTyped`) has no
index-sensitive premise. The measure is lexicographic: the source's size, then the target's.
Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m186B): **`t` is a target node of the field descent from `τ`**: well
    formed whenever `τ` is (under well-formed declarations), with valid lifetimes in every context
    where `τ`'s are. -/
def SubtypeTF.DescTgt_m186B (D : DeclCtx) (Δ : TyVarCtx) (τ t : Ty) : Prop :=
  (D.WellFormed → τ.WellFormed D Δ → t.WellFormed D Δ) ∧
    ∀ Θ, τ.ValidLifetimes Θ → t.ValidLifetimes Θ

namespace SubtypeTF.DescTgt_m186B

variable {D : DeclCtx} {Δ : TyVarCtx}

theorem refl {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ τ τ := ⟨fun _ => id, fun _ => id⟩

theorem trans {τ τ' t : Ty} (h₁ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (h₂ : SubtypeTF.DescTgt_m186B D Δ τ' t) : SubtypeTF.DescTgt_m186B D Δ τ t :=
  ⟨fun hD hw => h₂.1 hD (h₁.1 hD hw), fun Θ hv => h₂.2 Θ (h₁.2 Θ hv)⟩

theorem box {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ (.box τ) τ :=
  ⟨fun _ hw => Ty.WellFormed.box_iff.mp hw, fun _ hv => Ty.ValidLifetimes_box.mp hv⟩

theorem mutBorrow {α : Option LftVar} {p c : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.mutBorrow α p c) c :=
  ⟨fun _ hw => (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1,
    fun _ hv => (Ty.ValidLifetimes_mutBorrow.mp hv).2.2⟩

theorem mutLoan {α : Option LftVar} {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ (.mutLoan α τ) τ :=
  ⟨fun _ hw => (Ty.WellFormed.mutLoan_iff.mp hw).1, fun _ hv => (Ty.ValidLifetimes_mutLoan.mp hv).2⟩

theorem shrLoan {α : Option LftVar} {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ (.shrLoan α τ) τ :=
  ⟨fun _ hw => (Ty.WellFormed.shrLoan_iff.mp hw).1, fun _ hv => (Ty.ValidLifetimes_shrLoan.mp hv).2⟩

theorem ite0 {s : SymbolicId} {τ₀ τ₁ : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.ifThenElse s τ₀ τ₁) τ₀ :=
  ⟨fun _ hw => (Ty.WellFormed.ifThenElse_iff.mp hw).2.1,
    fun _ hv => (Ty.ValidLifetimes_ifThenElse.mp hv).1⟩

theorem ite1 {s : SymbolicId} {τ₀ τ₁ : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.ifThenElse s τ₀ τ₁) τ₁ :=
  ⟨fun _ hw => (Ty.WellFormed.ifThenElse_iff.mp hw).2.2,
    fun _ hv => (Ty.ValidLifetimes_ifThenElse.mp hv).2⟩

theorem tuple {τs : List Ty} {τ : Ty} (hm : τ ∈ τs) : SubtypeTF.DescTgt_m186B D Δ (.tuple τs) τ :=
  ⟨fun _ hw => Ty.WellFormed.tuple_iff.mp hw τ hm, fun _ hv => Ty.ValidLifetimes_tuple.mp hv τ hm⟩

theorem cons {T : String} {n : Nat} {τs υs : List Ty} {υ : Ty} (hm : υ ∈ υs) :
    SubtypeTF.DescTgt_m186B D Δ (.cons T n τs υs) υ :=
  ⟨fun _ hw => (Ty.WellFormed.cons_iff.mp hw).2.2 υ hm,
    fun _ hv => Ty.ValidLifetimes_cons.mp hv υ hm⟩

theorem resLoan {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) := by
  refine ⟨fun _ hw => ?_, fun _ hv => ?_⟩
  · obtain ⟨-, -, -, -, hf, -, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
    exact Ty.WellFormed.mutLoan_iff.mpr ⟨hf, hβ⟩
  · obtain ⟨-, hβ, -, -, hf⟩ := Ty.ValidLifetimes_resLoan.mp hv
    exact Ty.ValidLifetimes_mutLoan.mpr ⟨hβ, hf⟩

theorem resBorrow {α β : Option LftVar} {τ_p τ_f : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.resBorrow α τ_p β τ_f) (.mutBorrow β τ_f τ_p) := by
  refine ⟨fun _ hw => ?_, fun _ hv => ?_⟩
  · obtain ⟨hpf, hp, hf, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
    exact Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hpf, hf, hp, hβ⟩
  · obtain ⟨-, hβ, hp, hf⟩ := Ty.ValidLifetimes_resBorrow.mp hv
    exact Ty.ValidLifetimes_mutBorrow.mpr ⟨hβ, hf, hp⟩

theorem consAdt {T : String} {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
    {τs' : List Ty} (hT : D.HasTypeDecl T T_d) (hlen : τs'.length = T_d.typeVars.length)
    {k : Nat} (hk : k < (T_d.fieldTypes n αs' τs').length) :
    SubtypeTF.DescTgt_m186B D Δ (.adt T (αs'.map LftVar.ofOpt) τs') (T_d.fieldTypes n αs' τs')[k] := by
  refine ⟨fun hD hw => ?_, fun Θ hv => ?_⟩
  · obtain ⟨-, hτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
    exact TypeDecl.fieldTypes_wellFormed_of_args hD hT hlen.symm hτs k hk
  · obtain ⟨hαs, hτs⟩ := Ty.ValidLifetimes_adt.mp hv
    exact TypeDecl.fieldTypes_allLive
      (fun a ha => LftValidV_ofOpt.mp (hαs _ (List.mem_map_of_mem ha))) hτs n
      (List.getElem_mem hk)

end SubtypeTF.DescTgt_m186B

/-- Proof-only (merge m637A): a set of variants below a folded ADT stays below it after its
    variants are replaced by variants below the declared fields (Subtype-Variants-Adt). -/
theorem coreVariantsAdt_m638 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) {A : BC.LftSet} {T : String}
    {T_d : BC.TypeDecl} {τs τs' : List BC.Ty} {αs' : List (Option Lifetime)}
    {V₀ V₁ : List (Option (List BC.Ty))}
    (h : BC.Subtype D Δ Γ A (.variants T τs V₀) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hw : (BC.Ty.variants T τs V₀).WellFormed D Δ) (hlenV : V₁.length = V₀.length)
    (hd : D.HasTypeDecl T T_d)
    (hex : ∀ m υs, BC.Variants.lookup V₁ m = some υs → T_d.ctorExists m = [])
    (hlen : ∀ m υs, BC.Variants.lookup V₁ m = some υs →
      υs.length = (T_d.fieldTypes m αs' τs').length)
    (hf : ∀ m υs, BC.Variants.lookup V₁ m = some υs →
      ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes m αs' τs').length),
        BC.Subtype D Δ Γ A υs[k] (T_d.fieldTypes m αs' τs')[k]) :
    BC.Subtype D Δ Γ A (.variants T τs V₁) (.adt T (αs'.map BC.LftVar.ofOpt) τs') := by
  have hw' := h.wf_fwd hD hw
  obtain ⟨⟨T_d', hd', hlft, harity⟩, hτs', -⟩ := BC.Ty.WellFormed.adt_iff.mp hw'
  obtain rfl := hd.unique hd'
  obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain rfl := hd.unique hd₀
  obtain ⟨hτs, -⟩ := BC.Ty.WellFormed.variants_inv hw
  have hshape := (h.toCompat hD hw).toShape
  simp only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine .variantsAdt rfl rfl hd (by simpa using hlft.symm) hlenτ harity.symm (fun j hj => ?_)
    (by omega) hex rfl (fun m υs hm => ?_) (fun m υs hm k hk hk' => ?_)
  · refine BC.Compat.ofShape (hτs _ (List.getElem_mem hj))
      (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
    have := congrArg (fun l => l[j]?) hshape
    simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlenτ ▸ hj)] using this
  · rw [hlen m υs hm]
    simp [BC.TypeDecl.fieldTypes, BC.Constructor.types]
  · have hkf : k < (T_d.fieldTypes m αs' τs').length := by
      simpa [BC.TypeDecl.fieldTypes, BC.Constructor.types] using hk'
    rw [← BC.TypeDecl.getElem_fieldTypes hkf]
    exact hf m υs hm k hk hkf


/-- Proof-only (merge m637A): a set of variants with at most the variant `n'` below the
    constructor application `n'` stays below it after that variant is replaced by fields below the
    target's (Subtype-Variants-Cons). -/
theorem coreVariantsCons_m638 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) {A : BC.LftSet} {T : String} {n' : Nat}
    {τs τs' υs υs' : List BC.Ty} {V₀ V₁ : List (Option (List BC.Ty))}
    (h : BC.Subtype D Δ Γ A (.variants T τs V₀) (.cons T n' τs' υs'))
    (hw : (BC.Ty.variants T τs V₀).WellFormed D Δ) (hlenV : V₁.length = V₀.length)
    (hn : BC.Variants.lookup V₁ n' = some υs) (hnone : ∀ m, m ≠ n' → BC.Variants.lookup V₁ m = none)
    (hlenυ : υs.length = υs'.length)
    (hf : ∀ k (hk : k < υs.length), BC.Subtype D Δ Γ A υs[k] (υs'[k]'(hlenυ ▸ hk))) :
    BC.Subtype D Δ Γ A (.variants T τs V₁) (.cons T n' τs' υs') := by
  have hw' := h.wf_fwd hD hw
  obtain ⟨hτs', -, -⟩ := BC.Ty.WellFormed.cons_iff.mp hw'
  obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain ⟨hτs, -⟩ := BC.Ty.WellFormed.variants_inv hw
  have hshape := (h.toCompat hD hw).toShape
  simp only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine .variantsCons rfl rfl hd₀ (by omega) hlenτ (fun j hj => ?_) hn hnone hlenυ hf
  refine BC.Compat.ofShape (hτs _ (List.getElem_mem hj))
    (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
  have := congrArg (fun l => l[j]?) hshape
  simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (hlenτ ▸ hj)] using this

/-- Proof-only (merge m638A): **the target node `τ₀` of the field `k` of the variant `n` of a set
    of variants** in a structural target `τ`: the field of the same variant of a set of variants,
    the declared field of a folded ADT (constructor without existentials), or the field of the
    constructor application. -/
abbrev Ty.VariantsFieldStep_m638 (D : DeclCtx) (T : String) (n k : Nat) (τ τ₀ : Ty) : Prop :=
  (∃ τs' V' υs', τ = .variants T τs' V' ∧ Variants.lookup V' n = some υs' ∧
      υs'[k]? = some τ₀) ∨
    (∃ T_d αs' τs', τ = .adt T (αs'.map LftVar.ofOpt) τs' ∧ D.HasTypeDecl T T_d ∧
      T_d.ctorExists n = [] ∧ (T_d.fieldTypes n αs' τs')[k]? = some τ₀) ∨
    (∃ τs' υs', τ = .cons T n τs' υs' ∧ υs'[k]? = some τ₀)

/-- The target node names only lifetimes of the target. -/
theorem Ty.VariantsFieldStep_m638.lifetimes_subset {D : DeclCtx} {T : String} {n k : Nat}
    {τ τ₀ : Ty} (h : Ty.VariantsFieldStep_m638 D T n k τ τ₀) : τ₀.lifetimes ⊆ τ.lifetimes := by
  rcases h with ⟨τs', V', υs', rfl, hl, hk⟩ | ⟨T_d, αs', τs', rfl, -, -, hF⟩ |
    ⟨τs', υs', rfl, hk⟩
  · exact fun x hx => Ty.mem_lifetimes_variants.mpr
      ⟨υs', Variants.lookup_mem hl, _, List.mem_of_getElem? hk, hx⟩
  · exact Ty.ArlPathAt.fieldType_lifetimes_subset hF
  · intro x hx
    simp only [Ty.lifetimes]
    exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨_, List.mem_of_getElem? hk, hx⟩)

/-- The target node is determined by the target, the variant and the field. -/
theorem Ty.VariantsFieldStep_m638.det {D : DeclCtx} {T : String} {n k : Nat} {τ τ₀ τ₁ : Ty}
    (h₀ : Ty.VariantsFieldStep_m638 D T n k τ τ₀) (h₁ : Ty.VariantsFieldStep_m638 D T n k τ τ₁) :
    τ₀ = τ₁ := by
  rcases h₀ with ⟨τs', V', υs', rfl, hl, hk⟩ | ⟨T_d, αs', τs', rfl, hd, -, hF⟩ |
    ⟨τs', υs', rfl, hk⟩
  · rcases h₁ with ⟨τs₁, V₁, υs₁, he, hl₁, hk₁⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩
    · simp only [Ty.variants.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      rw [hl] at hl₁
      cases hl₁
      rw [hk] at hk₁
      exact Option.some.inj hk₁
    · cases he
    · cases he
  · rcases h₁ with ⟨_, _, _, he, -⟩ | ⟨T_d₁, αs₁, τs₁, he, hd₁, -, hF₁⟩ | ⟨_, _, he, -⟩
    · cases he
    · simp only [Ty.adt.injEq] at he
      obtain ⟨-, hα, rfl⟩ := he
      have hα' : αs' = αs₁ := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hα
      subst hα'
      obtain rfl := hd.unique hd₁
      rw [hF] at hF₁
      exact Option.some.inj hF₁
    · cases he
  · rcases h₁ with ⟨_, _, _, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨τs₁, υs₁, he, hk₁⟩
    · cases he
    · cases he
    · simp only [Ty.cons.injEq] at he
      obtain ⟨-, -, rfl, rfl⟩ := he
      rw [hk] at hk₁
      exact Option.some.inj hk₁

/-- The target of a step is a structural target. -/
theorem Ty.VariantsFieldStep_m638.str {D : DeclCtx} {T : String} {n k : Nat} {τ τ₀ : Ty}
    (h : Ty.VariantsFieldStep_m638 D T n k τ τ₀) :
    (∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
      ∃ T' n' τs' υs', τ = .cons T' n' τs' υs' := by
  rcases h with ⟨τs', V', -, rfl, -⟩ | ⟨-, αs', τs', rfl, -⟩ | ⟨τs', υs', rfl, -⟩
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, rfl⟩)
  · exact .inr (.inr ⟨_, _, _, _, rfl⟩)

/-- **A trans-free subtyping at a set of variants entered at a field of a present variant**
    (merge m638A): at a structural target (a set of variants, a folded ADT, a constructor) the
    field `k` of the variant `n` of the source is below a field `τ₀` of the target (the target
    node of a descent); every field below `τ₀` rebuilds the subtyping (Subtype-Refl,
    Subtype-Variants, Subtype-Variants-Adt, Subtype-Variants-Cons, Subtype-Variants-Struct). -/
theorem SubtypeTF.variants_fieldStep_m638 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {Α : LftSet} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    {τ : Ty} {n : Nat} {υs : List Ty} {k : Nat} {σ₀ : Ty}
    (hwf : (Ty.variants T τs V).WellFormed D Δ) (h : SubtypeTF D Δ Γ Α (.variants T τs V) τ)
    (hstr : (∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
      ∃ T' n' τs' υs', τ = .cons T' n' τs' υs')
    (hl : Variants.lookup V n = some υs) (hk : υs[k]? = some σ₀) :
    ∃ τ₀, SubtypeTF D Δ Γ Α σ₀ τ₀ ∧ SubtypeTF.DescTgt_m186B D Δ τ τ₀ ∧
      Ty.VariantsFieldStep_m638 D T n k τ τ₀ ∧
      ∀ σ₀', SubtypeTF D Δ Γ Α σ₀' τ₀ →
        SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some (υs.set k σ₀')))) τ := by
  obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
  have hnV : n < V.length := Variants.lt_length_of_lookup hl
  have hwσ : σ₀.WellFormed D Δ := by
    rw [← e₀]
    exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
  have h₀ := h
  cases h with
  | refl he =>
      subst he
      refine ⟨σ₀, .refl rfl, ⟨fun _ _ => hwσ, fun _ hv => ?_⟩, .inl ⟨τs, V, υs, rfl, hl, hk⟩,
        fun σ₀' hσ' => SubtypeTF.variants_setField_m638 hD hwf h₀ hl hl hkl fun _ => by
          rw [e₀]
          exact hσ'⟩
      exact Ty.ValidLifetimes_variants.mp hv υs (Variants.lookup_mem hl) _ (List.mem_of_getElem? hk)
  | @variants _ _ _ _ T₁ τs₁ τs' V₁ V' h0 h1 _ hnone hlen hall =>
      simp only [Ty.variants.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      subst h1
      obtain ⟨υs', hl'⟩ := Option.ne_none_iff_exists'.mp
        (hnone n (by rw [hl]; exact Option.some_ne_none _))
      have hkl' : k < υs'.length := hlen n υs υs' ⟨hl, hl'⟩ ▸ hkl
      refine ⟨υs'[k], by rw [← e₀]; exact hall n υs υs' ⟨hl, hl'⟩ k hkl hkl',
        ⟨fun _ hw => (Ty.WellFormed.variants_inv hw).2 _ _ hl' _ hkl',
          fun _ hv => Ty.ValidLifetimes_variants.mp hv υs' (Variants.lookup_mem hl') _
            (List.getElem_mem hkl')⟩,
        .inl ⟨τs', V', υs', rfl, hl', List.getElem?_eq_getElem hkl'⟩,
        fun σ₀' hσ' => SubtypeTF.variants_setField_m638 hD hwf h₀ hl hl' hkl fun _ => hσ'⟩
  | @variantsAdt _ _ _ _ T₁ T_d αs' τs₁ τs' V₁ h0 h1 hcore hd hex hlen hall =>
      simp only [Ty.variants.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      subst h1
      have hlenμ := hlen n υs hl
      have hkf : k < (T_d.fieldTypes n αs' τs').length := hlenμ ▸ hkl
      refine ⟨(T_d.fieldTypes n αs' τs')[k], by rw [← e₀]; exact hall n υs hl k hkl hkf,
        ⟨fun hD' hw => ?_, fun _ hv => ?_⟩,
        .inr (.inl ⟨T_d, αs', τs', rfl, hd, hex n υs hl, List.getElem?_eq_getElem hkf⟩),
        fun σ₀' hσ' => ?_⟩
      · obtain ⟨⟨T_d', hd', -, harity⟩, hτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
        obtain rfl := hd.unique hd'
        exact TypeDecl.fieldTypes_wellFormed_of_args hD' hd harity hτs k hkf
      · obtain ⟨hαs, hτs⟩ := Ty.ValidLifetimes_adt.mp hv
        exact TypeDecl.fieldTypes_allLive
          (fun a ha => LftValidV_ofOpt.mp (hαs _ (List.mem_map_of_mem ha))) hτs n
          (List.getElem_mem hkf)
      · have hex' : ∀ m υs₁, Variants.lookup (V.set n (some (υs.set k σ₀'))) m = some υs₁ →
            T_d.ctorExists m = [] := fun m υs₁ h1 => by
          by_cases hmn : m = n
          · subst hmn
            exact hex _ _ hl
          · rw [Variants.lookup_set_ne hmn] at h1
            exact hex m υs₁ h1
        have hlen' : ∀ m υs₁, Variants.lookup (V.set n (some (υs.set k σ₀'))) m = some υs₁ →
            υs₁.length = (T_d.fieldTypes m αs' τs').length := fun m υs₁ h1 => by
          by_cases hmn : m = n
          · subst hmn
            rw [Variants.lookup_set_self hnV] at h1
            cases h1
            simpa using hlenμ
          · rw [Variants.lookup_set_ne hmn] at h1
            exact hlen m υs₁ h1
        have hall' : ∀ m υs₁, Variants.lookup (V.set n (some (υs.set k σ₀'))) m = some υs₁ →
            ∀ j (hj : j < υs₁.length) (hj' : j < (T_d.fieldTypes m αs' τs').length),
              SubtypeTF D Δ Γ Α υs₁[j] (T_d.fieldTypes m αs' τs')[j] := by
          intro m υs₁ h1 j hj hj'
          by_cases hmn : m = n
          · subst hmn
            rw [Variants.lookup_set_self hnV] at h1
            cases h1
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              exact hσ'
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall m υs hl j (by simpa using hj) hj'
          · rw [Variants.lookup_set_ne hmn] at h1
            exact hall m υs₁ h1 j hj hj'
        exact .variantsAdt rfl rfl (coreVariantsAdt_m638 hD hcore hwf (by simp) hd hex' hlen'
          fun m υs hm j hj hj' => (hall' m υs hm j hj hj').toSubtype) hd hex' hlen' hall'
  | @variantsCons _ _ _ _ T₁ n' τs₁ τs' υs' V₁ h0 h1 hcore hnone hlen hall =>
      simp only [Ty.variants.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      subst h1
      have hn' : n = n' := by
        by_contra hne
        rw [hnone n hne] at hl
        cases hl
      subst hn'
      have hkl' : k < υs'.length := hlen υs hl ▸ hkl
      refine ⟨υs'[k], by rw [← e₀]; exact hall υs hl k hkl hkl',
        ⟨fun _ hw => (Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hkl'),
          fun _ hv => Ty.ValidLifetimes_cons.mp hv _ (List.getElem_mem hkl')⟩,
        .inr (.inr ⟨τs', υs', rfl, List.getElem?_eq_getElem hkl'⟩), fun σ₀' hσ' => ?_⟩
      have hlen₁ : (υs.set k σ₀').length = υs'.length := by simpa using hlen υs hl
      have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
          SubtypeTF D Δ Γ Α (υs.set k σ₀')[j] υs'[j] := by
        intro j hj hj'
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          exact hσ'
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact hall υs hl j (by simpa using hj) hj'
      have hW1 : Variants.lookup (V.set n (some (υs.set k σ₀'))) n = some (υs.set k σ₀') :=
        Variants.lookup_set_self hnV
      have hnone' : ∀ m, m ≠ n → Variants.lookup (V.set n (some (υs.set k σ₀'))) m = none :=
        fun m hm => (Variants.lookup_set_ne hm).trans (hnone m hm)
      exact .variantsCons rfl rfl
        (coreVariantsCons_m638 hD hcore hwf (by simp) hW1 hnone' hlen₁
          fun j hj => (hfld j hj (hlen₁ ▸ hj)).toSubtype)
        hnone' (fun ws hws => by rw [hW1] at hws; cases hws; exact hlen₁)
        (fun ws hws j hj hj' => by rw [hW1] at hws; cases hws; exact hfld j hj hj')
  | @variantsStruct _ _ _ _ T₁ T_d τs₁ τs' υs' V₁ h0 h1 hcore hd hone hex0 hlen hall =>
      simp only [Ty.variants.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      subst h1
      obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
      obtain rfl := hd.unique hd₀
      have hn0 : n = 0 := by omega
      subst hn0
      have hkl' : k < υs'.length := hlen υs hl ▸ hkl
      refine ⟨υs'[k], by rw [← e₀]; exact hall υs hl k hkl hkl',
        ⟨fun _ hw => (Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hkl'),
          fun _ hv => Ty.ValidLifetimes_cons.mp hv _ (List.getElem_mem hkl')⟩,
        .inr (.inr ⟨τs', υs', rfl, List.getElem?_eq_getElem hkl'⟩), fun σ₀' hσ' => ?_⟩
      have hlen₁ : (υs.set k σ₀').length = υs'.length := by simpa using hlen υs hl
      have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
          SubtypeTF D Δ Γ Α (υs.set k σ₀')[j] υs'[j] := by
        intro j hj hj'
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          exact hσ'
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact hall υs hl j (by simpa using hj) hj'
      have hW1 : Variants.lookup (V.set 0 (some (υs.set k σ₀'))) 0 = some (υs.set k σ₀') :=
        Variants.lookup_set_self hnV
      have hnone' : ∀ m, m ≠ 0 → Variants.lookup (V.set 0 (some (υs.set k σ₀'))) m = none :=
        fun m hm => by
          have hle : (V.set 0 (some (υs.set k σ₀'))).length ≤ m := by
            simp only [List.length_set]
            omega
          unfold Variants.lookup
          rw [List.getElem?_eq_none hle]
          rfl
      exact .variantsStruct rfl rfl
        (coreVariantsCons_m638 hD hcore hwf (by simp) hW1 hnone' hlen₁
          fun j hj => (hfld j hj (hlen₁ ▸ hj)).toSubtype)
        hd hone hex0 (fun ws hws => by rw [hW1] at hws; cases hws; exact hlen₁)
        (fun ws hws j hj hj' => by rw [hW1] at hws; cases hws; exact hfld j hj hj')
  | _ =>
      exfalso
      rcases hstr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · subst_vars
        simp only [reduceCtorEq] at *
      · subst_vars
        simp only [reduceCtorEq] at *
      · subst_vars
        simp only [reduceCtorEq] at *

/-- Proof-only (round 32): the outcomes of the descent of `σ ≤ τ` along a path `P` of the source
    to `u`: `u` reached (below a target node `t`, at an index `Α'`), or a node judgement
    (`SubtypeTF.ArlPreJ`) at a prefix `P₁`; each with the rebuild for any replacement. Round
    m186B: in the first outcome `t` is a target node of the descent (`SubtypeTF.DescTgt_m186B`:
    well formed and valid where `τ` is); round m250A (m246C's X0, C4 of `reports/bc3-wI-m228-census.md`):
    so is the node `t` of the second outcome (the judgement's target, e.g. the dead borrow type of
    a Dead-Right crossing strictly above `u`). -/
def SubtypeTF.FieldDescRes_fwv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ t Α', SubtypeTF D Δ Γ Α' u t ∧ SubtypeTF.DescTgt_m186B D Δ τ t ∧
    ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧ SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    SubtypeTF.DescTgt_m186B D Δ τ t ∧
    ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ)

namespace SubtypeTF.FieldDescRes_fwv

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Through a target peel: the source unchanged, the rebuild composed. -/
theorem peel {Α Α' : LftSet} {σ τ τ' u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescRes_fwv D Δ Γ Α' σ τ' P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s τ' → SubtypeTF D Δ Γ Α s τ) :
    SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs, ht, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hr⟩
  · exact .inl ⟨t, Β, hs, hτ.trans ht, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hτ.trans ht, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩

/-- Through a source step `e` into the child `σ₀` (a congruence or a source peel). -/
theorem down {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h : SubtypeTF.FieldDescRes_fwv D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (e :: Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (e :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ (e :: P) u := by
  rcases h with ⟨t, Β, hs, ht, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hr⟩
  · refine .inl ⟨t, Β, hs, hτ.trans ht, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj, hτ.trans ht,
      fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

/-- Through a source step of several path elements (the variant and field of a set of
    variants, merge m638A). -/
theorem downs {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {E P : PathElems}
    (h : SubtypeTF.FieldDescRes_fwv D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (E ++ Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (E ++ Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ (E ++ P) u := by
  rcases h with ⟨t, Β, hs, ht, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hr⟩
  · refine .inl ⟨t, Β, hs, hτ.trans ht, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨E ++ P₁, P₂, u₁, t, Β, by rw [hP, List.append_assoc], hstep hst, hj,
      hτ.trans ht, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

end SubtypeTF.FieldDescRes_fwv

/-- (round m250A, C4) **Trans-free inversion at a reserved-borrow target**: a mutable borrow type
    below a reserved-borrow type is below it by Subtype-ReservedBorrow-Right only, i.e. below the
    mutable borrow type `&β mut (τ_f | τ_p)`, with `τ_f` well formed (as
    `SubtypeTF.resBorrow_img_arlCases`, keeping the rule's well-formedness premise). -/
theorem SubtypeTF.mutBorrow_resBorrow_inv_m250A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option LftVar} {a' b : Option Lifetime} {p c τ_p τ_f : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow α p c)
      (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f)) :
    SubtypeTF D Δ Γ Α (.mutBorrow α p c) (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) ∧
      Ty.WellFormed D Δ τ_f := by
  cases h with
  | resBorrowRight h1 hsub hwf =>
      simp only [Ty.resBorrow.injEq] at h1
      obtain ⟨-, rfl, e, rfl⟩ := h1
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e'
      subst e'
      exact ⟨by simpa only [LftVar.monadLift_eq_ofOpt] using hsub, hwf⟩
  | _ => simp only [reduceCtorEq] at *

/-- (round m250A, C4 of `reports/bc3-wI-m228-census.md`, m246C's X0) **A reached outcome at a
    reserved-borrow image continues to the mutable-borrow type below it**: when the descent
    reaches a mutable borrow `u` at a target node `res(a', τ_p, b, τ_f)`, the judgement is
    Subtype-ReservedBorrow-Right (`SubtypeTF.mutBorrow_resBorrow_inv_m250A`), so `u` is reached at
    the target node `&b mut (τ_f | τ_p)` (`SubtypeTF.DescTgt_m186B.resBorrow`), with the rebuild
    composed through the same rule. So the slice "(F′) a reserved-borrow image" of the fold pass's
    residue is the mutable-borrow image case: Dead-Right below it is the branch `hdrt`. -/
theorem SubtypeTF.FieldDescRes_fwv.reachedResBorrow_m250A {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : LftSet} {σ τ : Ty} {P : PathElems} {α : Option LftVar} {p c : Ty}
    {a' b : Option Lifetime} {τ_p τ_f : Ty}
    (hs : SubtypeTF D Δ Γ Α' (.mutBorrow α p c)
      (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f))
    (ht : SubtypeTF.DescTgt_m186B D Δ τ (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f))
    (hr : ∀ w σ', Ty.LoanReplaceFP σ P (.mutBorrow α p c) w σ' →
      SubtypeTF D Δ Γ Α' w (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f) →
      SubtypeTF D Δ Γ Α σ' τ) :
    SubtypeTF D Δ Γ Α' (.mutBorrow α p c) (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) ∧
      SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) ∧
      ∀ w σ', Ty.LoanReplaceFP σ P (.mutBorrow α p c) w σ' →
        SubtypeTF D Δ Γ Α' w (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) → SubtypeTF D Δ Γ Α σ' τ := by
  obtain ⟨hs', hwf⟩ := SubtypeTF.mutBorrow_resBorrow_inv_m250A hs
  refine ⟨hs', ht.trans .resBorrow, fun w σ' hrep hw => hr w σ' hrep ?_⟩
  exact .resBorrowRight (α := a') (β := b) (τ_p := τ_p) (τ_f := τ_f)
    (by simp only [LftVar.monadLift_eq_ofOpt]) (by simpa only [LftVar.monadLift_eq_ofOpt] using hw)
    hwf

/-- A closed lifetime variable is a lifted lifetime. -/
theorem LftVar.closed_lift_fwv {α : Option LftVar} (h : LftVar.ClosedIn [] α) :
    ∃ a : Option Lifetime, (a : Option LftVar) = α := by
  rcases α with _ | (x | ⟨d, i⟩)
  · exact ⟨none, rfl⟩
  · exact ⟨some x, rfl⟩
  · simp [LftVar.ClosedIn] at h

/-- **Subtype-Refl decomposed by congruences along a path through loans**. -/
theorem LoanCongrFP.refl_fwv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ {σ P u}, Ty.LoanAtFP σ P u → σ.WellFormed D Δ → ∀ {Α : LftSet},
      ∃ Α', LoanCongrFP D Δ Γ Α σ σ P u u Α' := by
  intro σ P u h
  induction h with
  | nil => exact fun _ {Α} => ⟨Α, .nil (.refl rfl)⟩
  | box _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.box_iff.mp hw) (Α := Α)
      exact ⟨Α', .box h⟩
  | tuple hget _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget)) (Α := Α)
      exact ⟨Α', .tuple hget hget rfl (fun _ _ => .refl rfl) h⟩
  | cons hget _ ih =>
      intro hw Α
      obtain ⟨hτs, -, hυs⟩ := Ty.WellFormed.cons_iff.mp hw
      obtain ⟨Α', h⟩ := ih (hυs _ (List.mem_of_getElem? hget)) (Α := Α)
      exact ⟨Α', .cons hget hget rfl (fun _ _ => Compat.reflOld rfl) rfl (fun _ _ => .refl rfl)
        (fun j hj => hτs _ (List.getElem_mem hj)) h⟩
  | mutBorrow _ ih =>
      intro hw Α
      obtain ⟨-, hwp, hwc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      obtain ⟨Α', h⟩ := ih hwc (Α := LftSet.filterLe Γ a Α)
      exact ⟨Α', .mutBorrow (LftLe.reflOld rfl) (.refl rfl) hwp h⟩
  | mutLoan _ ih =>
      intro hw Α
      obtain ⟨hwc, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      obtain ⟨Α', h⟩ := ih hwc (Α := Α)
      exact ⟨Α', .mutLoan (LftLe.reflOld rfl) h⟩
  | shrLoan _ ih =>
      intro hw Α
      obtain ⟨hwc, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      obtain ⟨Α', h⟩ := ih hwc (Α := insert a Α)
      exact ⟨Α', .shrLoan (LftLe.reflOld rfl) h⟩
  | ite0 _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 (Α := Α)
      exact ⟨Α', .ite0 (.refl rfl) h⟩
  | ite1 _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 (Α := Α)
      exact ⟨Α', .ite1 (.refl rfl) h⟩
  | variants hl hk _ ih =>
      intro hw Α
      obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨Α', h⟩ := ih (by rw [← e₀]; exact (Ty.WellFormed.variants_inv hw).2 _ _ hl _ hkl)
        (Α := Α)
      exact ⟨Α', .variants hw (.refl rfl) hl hl hk hk (fun σ' hσ' =>
        SubtypeTF.variants_setField_m638 hD hw (.refl rfl) hl hl hkl fun _ => by
          rw [e₀]
          exact hσ') h⟩

/-- **The field descent along a loan path of the source** (`reports/bc3-inv-fold15.md` §2.1):
    see the module docstring. By induction on the source's size, then the target's. -/
theorem SubtypeTF.fieldDesc_fwv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ (n m : Nat) {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      σ.size < n → τ.size < m → Ty.LoanAtFP σ P u → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ P u := by
  intro n
  induction n with
  | zero =>
      intro m Α σ τ P u hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ihn =>
  intro m
  induction m with
  | zero =>
      intro Α σ τ P u hn hm
      exact absurd hm (Nat.not_lt_zero _)
  | succ m ihm =>
  intro Α σ τ P u hn hm hσ hwf h
  -- a source child: any target
  have child : ∀ {Α₀ : LftSet} {σ₀ τ₀ : Ty} {P₀ : PathElems}, σ₀.size < σ.size →
      Ty.LoanAtFP σ₀ P₀ u → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ Α₀ σ₀ τ₀ →
      SubtypeTF.FieldDescRes_fwv D Δ Γ Α₀ σ₀ τ₀ P₀ u := fun {_ _ τ₀ _} hlt hσ₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hσ₀ hw₀ h₀
  cases P with
  | nil =>
      cases hσ.nil_inv
      refine .inl ⟨τ, Α, h, .refl, fun w σ' hr hw => ?_⟩
      cases hr
      exact hw
  | cons e P =>
  /- merge m638A: a set of variants of the source, entered at a field of a present variant -/
  have vcase : ∀ {T τs V}, σ = .variants T τs V →
      ((∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
        ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
      SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ (e :: P) u := by
    intro T τs V hσv hstr
    subst hσv
    cases hσ with
    | @variants _ _ _ nv υs k σ₀ _ P' hl hk hσ' =>
        obtain ⟨τ₀, hc, hτ, -, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hk
        obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
        have hlt : σ₀.size < (Ty.variants T τs V).size := by
          have h₁ := Tys.size_lt_of_mem (List.mem_of_getElem? hk)
          have h₂ := Variants.size_lt_of_mem (Variants.lookup_mem hl)
          simp only [Ty.size]
          omega
        have hw₀ : σ₀.WellFormed D Δ := by
          rw [← e₀]
          exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
        exact (child hlt hσ' hw₀ hc).downs (E := [.field nv, .field k]) hτ
          (fun h' => .variants hl hk h') fun hr => by
            cases hr with
            | variants hl₀ hk₀ hr' =>
                rw [hl] at hl₀
                cases hl₀
                rw [hk] at hk₀
                cases hk₀
                exact ⟨_, hr', hreb _⟩
  cases h with
  | variants h0 h1 => exact vcase h0 (.inl ⟨_, _, _, h1⟩)
  | variantsAdt h0 h1 => exact vcase h0 (.inr (.inl ⟨_, _, _, h1⟩))
  | variantsCons h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | variantsStruct h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := LoanCongrFP.refl_fwv hD (Γ := Γ) (Α := Α) hσ hwf
      exact .inl ⟨u, Α', hcg.leaf,
        ⟨fun _ hw' => hσ.wellFormed hw', fun _ hv => hσ.allValid hv⟩, fun w σ' hr hw => hcg.replace hr hw⟩
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      have hw := Ty.WellFormed.ifThenElse_iff.mp hwf
      cases hσ with
      | ite0 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc₀).down .ite0 .ite0
            fun hr => ?_
          cases hr with
          | ite0 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc hc₁⟩
      | ite1 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.2 hc₁).down .ite1 .ite1
            fun hr => ?_
          cases hr with
          | ite1 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc₀ hc⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      subst h0 h1
      cases hσ with
      | mutBorrow hσ' =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutBorrow .mutBorrow
            fun hr => ?_
          cases hr with
          | mutBorrow hr' => exact ⟨_, hr', fun hc' => .mutBorrow rfl rfl hge hp hc' hwfp⟩
  | mutLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutLoan .mutLoan
            fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoan rfl rfl hle hc'⟩
  | shrLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .shrLoan .shrLoan
            fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoan rfl rfl hle hc'⟩
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      simp only [LftVar.monadLift_eq_ofOpt] at hsub hm
      have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      have hτ : SubtypeTF.DescTgt_m186B D Δ
          (.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c
            (β >>= fun a => pure (LftVar.free a)) τ_f) (.mutLoan (LftVar.ofOpt β) τ_f) := by
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]
        exact .resLoan
      exact (ihm hn hlt hσ hwf hsub).peel hτ fun h' => .resLoanRight (α := α) (β := β)
        (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
        (by simpa only [LftVar.monadLift_eq_ofOpt] using h') hw₁ hw₂
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .resBorrow fun h' => .resBorrowRight rfl h' hwτ
  | shrLoanSubsumed h0 h1 hβ hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .shrLoan
            fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanSubsumed rfl rfl hβ hle hc'⟩
  | box h0 h1 hc =>
      subst h0 h1
      cases hσ with
      | box hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ'
            (Ty.WellFormed.box_iff.mp hwf) hc).down .box .box fun hr => ?_
          cases hr with
          | box hr' => exact ⟨_, hr', fun hc' => .box rfl rfl hc'⟩
  | @tuple _ _ _ _ τs τs' h0 h1 hlen hall =>
      subst h0 h1
      cases hσ with
      | @tuple _ i σ₀ _ _ hget hσ' =>
          obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall i hi
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.tuple τs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' (Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget))
            hc).down (.tuple (List.getElem_mem _)) (fun h => .tuple hget h) fun hr => ?_
          cases hr with
          | tuple hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .tuple rfl rfl (by simpa using hlen) fun j hj => ?_⟩
              have hj' : j < τs.length := by simpa using hj
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j hj'
  | @bot _ _ _ _ _ A h0 h1 hf hc hwA =>
      subst h0 h1
      exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil, .inl ⟨A, rfl, .bot rfl rfl hf hc hwA⟩, .refl,
        fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | mutLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .mutLoan
            fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hd hc'⟩
  | shrLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .shrLoan
            fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanDeadLeft rfl rfl hd hc'⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        exact (ihm hn hlt hσ hwf hsub).peel .mutLoan (.mutLoanRight rfl rfl)
      · exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil,
          .inr (.inl ⟨ρ, τ', rfl, hρ, hsub, hf⟩),
          by simpa only [LftVar.monadLift_eq_ofOpt] using SubtypeTF.DescTgt_m186B.refl,
          fun w σ' hr hw => by
            cases hr
            simpa only [LftVar.monadLift_eq_ofOpt] using hw⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .mutLoan (.mutLoanRight rfl rfl)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .shrLoan (.shrLoanRight rfl rfl)
  | @cons _ _ _ _ T n τs τs' υs υs' h0 h1 hlenτ hcomp hlenυ hall hwf' =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall k hk
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.cons T n τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hc).down (.cons (List.getElem_mem _)) (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .cons rfl rfl hlenτ hcomp (by simpa using hlenυ)
                (fun j hj => ?_) hwf'⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consAdt _ _ _ _ T T_d n' αs' τs τs' υs τf hlenTV h0 h1 hd hl hlenτ hc hw hnc hex hf hlenυ hall =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down (by subst hf; exact .consAdt hd hlenTV _) (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .consAdt hlenTV rfl rfl hd hl hlenτ hc hw hnc hex hf
                (by simpa using hlenυ) fun j hj => ?_⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consVariants _ _ _ _ T n' τs τs' υs υs' V' h0 h1 hcore hlk hlenυ hall =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hk' : k < υs'.length := hlenυ ▸ hk
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          have hτ : SubtypeTF.DescTgt_m186B D Δ (.variants T τs' V') υs'[k] :=
            ⟨fun _ hw => (Ty.WellFormed.variants_inv hw).2 n' υs' hlk k hk',
              fun _ hv => Ty.ValidLifetimes_variants.mp hv υs' (Variants.lookup_mem hlk) _
                (List.getElem_mem hk')⟩
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down hτ (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | @cons _ _ _ _ _ _ σ₀' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => ?_⟩
              have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
                  SubtypeTF D Δ Γ Α (υs.set k σ₀')[j] υs'[j] := by
                intro j hj hj'
                have hj₀ : j < υs.length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hc'
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj₀
              have hlen' : (υs.set k σ₀').length = υs'.length := by simpa using hlenυ
              exact .consVariants rfl rfl
                (Subtype.cons_variants_fields hD hcore hwf hlk hlen'
                  fun j hj hj' => (hfld j hj hj').toSubtype)
                hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj)
  | mutBorrowDeadRight h1 hd hf _ hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩), .refl,
        fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | shrBorrowDeadRight h1 hd hf hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩), .refl,
        fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | _ =>
      subst_vars
      cases hσ

/-- A path through loans reads one node. -/
theorem Ty.LoanAtFP.det_fwv : ∀ {τ P u u'}, Ty.LoanAtFP τ P u → Ty.LoanAtFP τ P u' →
    u = u' := by
  intro τ P u u' h
  induction h with
  | nil => exact fun h' => h'.nil_inv.symm
  | box _ ih =>
      intro h'
      cases h' with
      | box h' => exact ih h'
  | tuple hget _ ih =>
      intro h'
      cases h' with
      | tuple hget' h' =>
          rw [hget] at hget'
          cases hget'
          exact ih h'
  | cons hget _ ih =>
      intro h'
      cases h' with
      | cons hget' h' =>
          rw [hget] at hget'
          cases hget'
          exact ih h'
  | mutBorrow _ ih =>
      intro h'
      cases h' with
      | mutBorrow h' => exact ih h'
  | mutLoan _ ih =>
      intro h'
      cases h' with
      | mutLoan h' => exact ih h'
  | shrLoan _ ih =>
      intro h'
      cases h' with
      | shrLoan h' => exact ih h'
  | ite0 _ ih =>
      intro h'
      cases h' with
      | ite0 h' => exact ih h'
  | ite1 _ ih =>
      intro h'
      cases h' with
      | ite1 h' => exact ih h'
  | variants hl hk _ ih =>
      intro h'
      cases h' with
      | variants hl' hk' h' =>
          rw [hl] at hl'
          cases hl'
          rw [hk] at hk'
          cases hk'
          exact ih h'

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The empty BC prefix of a path through loans: the value itself. -/
private theorem Value.SLPathFP.split_nil_fwv {v : Value} {R : PathElems} {R' P₂ : BC.PathElems}
    (h : v.SLPathFP R R') (hP : R' = [] ++ P₂) :
    ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.SLPathFP R₁ [] ∧ ∀ {N}, Read v R₁ N → N.SLPathFP R₂ P₂ :=
  ⟨[], R, rfl, .nil, fun hr => by
    cases Read.det hr (.base rfl rfl)
    rw [List.nil_append] at hP
    exact hP ▸ h⟩

/-- **A split of the BC path of a path through loans is the image of a split of the path**
    (a hidden shared loan's `.loan` goes with either side). -/
theorem Value.SLPathFP.split_fwv {v : Value} {R : PathElems} {R' : BC.PathElems}
    (h : v.SLPathFP R R') : ∀ {P₁ P₂ : BC.PathElems} {y : BC.Ty}, R' = P₁ ++ P₂ →
      BC.Ty.LoanAtFP v.toBC P₁ y → ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.SLPathFP R₁ P₁ ∧ ∀ {N}, Read v R₁ N → N.SLPathFP R₂ P₂ := by
  induction h with
  | nil =>
      intro P₁ P₂ _ hP _
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hP.symm
      exact Value.SLPathFP.split_nil_fwv .nil rfl
  | @box v P P' h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.box h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | box hx' => exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.deref :: R₁, R₂, rfl, .box hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.mutBorrow h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | mutBorrow hx' => exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.deref :: R₁, R₂, rfl, .mutBorrow hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @tuple vs i v P P' hget h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.tuple hget h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | tuple hg hx' =>
            rw [List.getElem?_map, hget] at hg
            cases hg
            exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.field i :: R₁, R₂, rfl, .tuple hget hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.adt hget h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | cons hg hx' =>
            rw [List.getElem?_map, hget] at hg
            cases hg
            exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.field i :: R₁, R₂, rfl, .adt hget hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @fakeMutLoan α v P P' h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.fakeMutLoan h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | mutLoan hx' => exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.loan :: R₁, R₂, rfl, .fakeMutLoan hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @shrLoanVis ℓ α v P P' h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.shrLoanVis h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | shrLoan hx' => exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.loan :: R₁, R₂, rfl, .shrLoanVis hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @shrLoanHid ℓ α v P P' h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.shrLoanHid h') hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP (by simpa only [Value.toBC] using hx)
      refine ⟨.loan :: R₁, R₂, rfl, .shrLoanHid hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @iteT s v τ_i_0 τ P P' h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.iteT h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | ite0 hx' => exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.ifThenElse :: R₁, R₂, rfl, .iteT hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @iteF s v τ_i_0 τ P P' h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.iteF h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | ite1 hx' => exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.ifThenElse :: R₁, R₂, rfl, .iteF hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @variants T n τs vs V i v P P' hn hget h' ih =>
      intro P₁ P₂ y hP hx
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.variants hn hget h') hP
      rcases P₁ with _ | ⟨x', P₁⟩
      · simp only [Value.toBC] at hx
        cases hx
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl, hP⟩ := hP
      have hx' : BC.Ty.LoanAtFP v.toBC P₁ y := by
        simp only [Value.toBC] at hx
        cases hx with
        | variants hl hg hx' =>
            rw [BC.Variants.lookup_set_self hn] at hl
            cases hl
            rw [List.getElem?_map, hget] at hg
            cases hg
            exact hx'
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP hx'
      refine ⟨.field i :: R₁, R₂, rfl, .variants hn hget hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest hcr

/-- **WRAP-V-F at the node judgement ending the field descent** (round 32,
    `reports/bc3-inv-fold15.md` §2.2): the pass's borrow `M` lies at a path `R` of the field `k`
    through structural heads, fake mutable loans, shared loans and if-then-else branches
    (`Value.SLPathFP`, BC image `R'`), and the descent of the field typing along `R'`
    (`BC.SubtypeTF.fieldDesc_fwv`) ends at a prefix `P₁` by Subtype-MutableLoan-RightForget at a
    region `ρ` not dead. The node `N` of the field at the matching prefix is wrapped as the
    self-typed `VML(ρ, ρ, N, toBC N, [])` over the loan spine (`Env.FoldWrapVStep.of_selfTyped`),
    the field re-checked by the descent's rebuild with the leaf `BC.SubtypeTF.selfRecheck_fwv`. -/
theorem Env.FoldWrapVStep.of_fieldDesc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {R' P₁ P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsR : vs[k].SLPathFP R R') (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ R) (hvR : vs[k].NoVmlAlong R) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hPe : R' = P₁ ++ P₂) (hst : BC.Ty.LoanAtFP vs[k].toBC P₁ u₁)
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := Value.SLPathFP.split_fwv hsR hPe hst
  obtain ⟨N, hrN, hR₂⟩ := hrM.split
  cases BC.Ty.LoanAtFP.det_fwv hst (hs₁.read_toBC hrN)
  refine Env.FoldWrapVStep.of_selfTyped hwf hhw hcur hget hQ hrK hk hs₁.loanSpine hrN hρl hfg
    (fun T_d' hT' hk'' f' hwv => ?_)
    ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, hR₂, fun hb => hbR (List.mem_append_right _ hb),
      hvR.drop hrN⟩
  cases hT.unique hT'
  have hrep := hs₁.write_toBC hrN hwv
  have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
    simp [Value.toBC, latestFuture]
  have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
    hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
  exact (hrb _ _ hrep hleaf).toSubtype

/-- **WRAP-V-F₀ at the end of a field descent** (the realization step):
    `Env.FoldWrapVStep.of_fieldDesc`. -/
theorem Env.FoldWrapVStep₀.of_fieldDesc₀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {R' P₁ P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsR : vs[k].SLPathFP R R') (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ R) (hvR : vs[k].NoVmlAlong R) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hPe : R' = P₁ ++ P₂) (hst : BC.Ty.LoanAtFP vs[k].toBC P₁ u₁)
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldWrapVStep₀ D Δ Γ Ω (Ω.update i out) :=
  (Env.FoldWrapVStep.of_fieldDesc hwf hhw hcur hget hQ hrK hk hsR hrM hbR hvR hT hk' hPe hst hρ
    hkill hfg hrb).imp fun _ h => h.to₀

/-- **The field descent applies to every folded field** (round 32): the field typing of a
    well-formed folded value `K`, at `K`'s index `Α`, inverts along the BC image `R'` of a path `R`
    through loans of the field `k` to the node `u` there (`BC.SubtypeTF.fieldDesc_fwv`): `u`'s
    image is reached, or a node judgement (Subtype-Bot, RightForget at a region not dead) ends the
    descent at a prefix. `Env.FoldWrapVStep.of_fieldDesc` consumes the RightForget outcome. -/
theorem Value.fieldDesc_of_wf_fwv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {R : PathElems} {R' : BC.PathElems} {u : Value} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    (hk : k < vs.length) (hsR : vs[k].SLPathFP R R') (hru : Read vs[k] R u) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.FieldDescRes_fwv D Δ.toBC Γh Α vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' u.toBC := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  exact ⟨T_d, hT, hk', BC.SubtypeTF.fieldDesc_fwv hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hsR.read_toBC hru) hfwf ((hty trivial k hk hk').toTransFree hD hfwf)⟩

end BorrowCheck.LLBCA

end
