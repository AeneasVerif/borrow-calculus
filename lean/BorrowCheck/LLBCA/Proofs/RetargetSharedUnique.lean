module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation
public import BorrowCheck.LLBCA.Proofs.RetargetLinks
public import BorrowCheck.BC.Proofs.Basic


@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem listChain_getD {α : Type} [Inhabited α]
    {R : α → α → Prop} {xs : List α} {n : Nat}
    {source target : α}
    (hlen : xs.length = n + 1)
    (hfirst : xs[0] = source)
    (hlast : xs[n] = target)
    (hsteps : ∀ i (hi : i < n), R xs[i] xs[i + 1]) :
    xs[0]? = some source ∧ xs[n]? = some target ∧
      ∀ i, i < n →
        R (xs[i]?.getD default) (xs[i + 1]?.getD default) := by
  have hzero : 0 < xs.length := by omega
  have hn : n < xs.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hzero, hfirst]
  · rw [List.getElem?_eq_getElem hn, hlast]
  · intro i hi
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    exact hsteps i hi

private theorem getElem_mem_withoutIndex {α : Type}
    (xs : List α) (i j : Nat) (hi : i < xs.length)
    (hj : j < xs.length) (hne : i ≠ j) :
    xs[i] ∈ xs.take j ++ xs.drop (j + 1) := by
  apply List.mem_append.mpr
  by_cases hlt : i < j
  · left
    have hiTake : i < (xs.take j).length := by simp; omega
    have heq : (xs.take j)[i] = xs[i] := by simp
    rw [← heq]
    exact List.getElem_mem hiTake
  · right
    let k := i - (j + 1)
    have hji : j < i := by omega
    have hk : k < (xs.drop (j + 1)).length := by
      simp [k]
      omega
    have heq : (xs.drop (j + 1))[k] = xs[i] := by
      simp [k]
      congr
      omega
    rw [← heq]
    exact List.getElem_mem hk

private theorem loanSet_subset_tuple_of_mem
    {v : Value} {vs : List Value} (hv : v ∈ vs) :
    v.loanSet ⊆ (Value.tuple vs).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ ⊢
  exact Values.loans_of_mem hv hℓ

private theorem alpha_le_of_subset {Γ : LftCtx} {Α Α' : BC.LftSet}
    (hΑ : Α ⊆ Α') : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ :=
  fun β hβ => ⟨β, hΑ hβ, .refl⟩

/-- LLBCα subtyping is monotone in the enclosing shared-loan set, exactly as
    `BC.Subtype.mono_alpha` is: every premise that reads `Α` reads it either
    through `∃ γ ∈ Α` (monotone), through an `insert β Α` that grows with it,
    or through a BC judgement that has its own monotonicity lemma.

    It is what lets an `Α`-agnostic judgement such as `SubtypeSteps`, whose
    individual steps carry unrelated indices, be combined with a
    well-formedness hypothesis at a *third* index: relax both to the union. -/
theorem Subtype.mono_alpha {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hΑ : Α ⊆ Α') :
    Subtype D Δ Γ Α' Λ v v' := by
  revert Α' hΑ
  apply Subtype.rec (t := hsub)
    (motive := fun Α Λ source target _ =>
      ∀ Α' : BC.LftSet, Α ⊆ Α' → Subtype D Δ Γ Α' Λ source target)
  case fnPtr =>
    intro Α Λ source target f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hs ht hshape hsub Α' hΑ
    exact .fnPtr hs ht hshape hsub
  case literalValue =>
    intro Α Λ source target lit hs ht Α' hΑ
    exact .literalValue hs ht
  case symbolicElim =>
    intro Α Λ source target s lv hs ht Α' hΑ
    exact .symbolicElim hs ht
  case symbolicSubtype =>
    intro Α Λ source target s vis lv lv' hs ht hi ih Α' hΑ
    exact .symbolicSubtype hs ht (ih Α' hΑ)
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hs ht hi hb ih Α' hΑ
    exact .ifThenElse hs ht (ih Α' hΑ) (hb.mono_alpha hΑ)
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih Α' hΑ
    exact .resLoan hs ht ha hb hp (ih _ (BC.LftSet.filterLe_mono hΑ)) hpre
      (hseq.relax_alpha (alpha_le_of_subset hΑ)) hd hf hty hvis
  case resBorrow =>
    intro Α Λ source target res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hs ht ha hb hpre hseq hf hd
      Α' hΑ
    exact .resBorrow hs ht ha hb hpre
      (hseq.relax_alpha (BC.LftSet.filterLe_relax (alpha_le_of_subset hΑ))) hf hd
  case cyclicResLoan =>
    intro Α Λ source target c vis vis' ℓ Α_c β₀ β β' f ts ts' hs ht hb hpre hseq hd Α' hΑ
    exact .cyclicResLoan hs ht hb hpre (hseq.relax_alpha (alpha_le_of_subset hΑ)) hd
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c β₀ β β' f₀ f f' p ts ts' hs ht hb hpre hf hseq Α' hΑ
    exact .cyclicResBorrow hs ht hb hpre hf
      (hseq.relax_alpha (BC.LftSet.filterLe_relax (alpha_le_of_subset hΑ)))
  case activatedResLoan =>
    intro Α Λ source target l l' α α' β β' p p' c c' f f' hs ht hb hd hl hty ih Α' hΑ
    exact .activatedResLoan hs ht (hb.mono_alpha hΑ) hd (ih Α' hΑ) (hty.mono_alpha hΑ)
  case activatedResBorrow =>
    intro Α Λ source target b b' α α' β β' p p' f f' hs ht hb hl hty ih Α' hΑ
    exact .activatedResBorrow hs ht (hb.mono_alpha hΑ) (ih Α' hΑ) (hty.mono_alpha hΑ)
  case activatedResLoanLeft =>
    intro Α Λ source target l α β p c f hs hf hd hl he ih Α' hΑ
    exact .activatedResLoanLeft hs hf hd (ih Α' hΑ) he
  case activatedResBorrowLeft =>
    intro Α Λ source target b α β p f hs hd hl he ih Α' hΑ
    exact .activatedResBorrowLeft hs hd (ih Α' hΑ) he
  case activatedResLoanRight =>
    intro Α Λ source target α β p c f ht hd hpc hcf hs Α' hΑ
    exact .activatedResLoanRight ht hd hpc hcf (hs.mono_alpha hΑ)
  case activatedResBorrowRight =>
    intro Α Λ source target α β p f ht hs Α' hΑ
    exact .activatedResBorrowRight ht (hs.mono_alpha hΑ)
  case refl =>
    intro Α Λ source target heq Α' hΑ
    exact .refl heq
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Α' hΑ
    exact .transRule (ih₀₁ Α' hΑ) (ih₁₂ Α' hΑ)
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih Α' hΑ
    exact .mutBorrow hsource htarget hle hp
      (ih _ (BC.LftSet.filterLe_mono hΑ))
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc Α' hΑ
    exact .deadMutBorrow hsource htarget hle hp hc
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared Α' hΑ
    exact .shrBorrow hsource htarget hle hshared
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared Α' hΑ
    exact .deadShrBorrow hsource htarget hle hshared
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead Α' hΑ
    exact .mutLoan hsource htarget hle hprefix
      (hseq.relax_alpha (alpha_le_of_subset hΑ)) hdead
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih Α' hΑ
    exact .virtualMutLoan hsource htarget hle hprefix
      (ih Α' hΑ) (hseq.relax_alpha (alpha_le_of_subset hΑ))
      (hbase.mono_alpha hΑ)
      (hforget.change_alpha_inside)
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih Α' hΑ
    exact .fakeMutLoan hsource htarget hle (ih Α' hΑ)
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih Α' hΑ
    exact .virtualMutLoanDeadLeft vl hsource hdead hlen hfirst hlast
      (fun i hi => ih i hi Α' hΑ) htos
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih Α' hΑ
    exact .fakeMutLoanDeadLeft hsource hdead (ih Α' hΑ)
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih Α' hΑ
    have hinsert : (if vis' then insert β Α else Α) ⊆
        (if vis' then insert β Α' else Α') := by
      cases vis' with
      | false => simpa using hΑ
      | true => simpa using Finset.insert_subset_insert β hΑ
    refine .shrLoan hsource htarget hle ?_ (ih _ hinsert)
    intro hvis
    rcases hguard hvis with hdead | ⟨γ, hγ, hγle⟩
    · exact Or.inl hdead
    · exact Or.inr ⟨γ, hΑ hγ, hγle⟩
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih Α' hΑ
    exact .shrLoanDeadLeft hsource hdead (ih Α' hΑ)
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih Α' hΑ
    exact .box hsource htarget (ih Α' hΑ)
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih Α' hΑ
    exact .tuple hsource htarget hlen (fun i hi => ih i hi Α' hΑ)
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih Α' hΑ
    refine .adt hsource htarget hshape hshape' hlenτ hcompτ
      (fun xs θ ys θ' hx hy => let h := hargs xs θ ys θ' hx hy; ⟨h.1, h.2.mono_alpha hΑ⟩)
      hη hφ hζ hex hlen
      (fun k hk => ih k hk Α' hΑ) ?_
    intro hcons'
    obtain ⟨T_d, αs', θ'₀, hsome, hfold, hd, hlenα, hnlt, hηl, hhas⟩ := hfields hcons'
    refine ⟨T_d, αs', θ'₀, hsome, hfold, hd, hlenα, hnlt, hηl, ?_⟩
    intro τf hτf k hk hk'
    exact BC.Subtype.mono_alpha (hhas τf hτf k hk hk') hΑ
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hs ht hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih Α' hΑ
    exact .variants hs ht hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀ hnone hincl₀ hlenμ₀
      (fun m μs μs' h l hl hl' => (hμ₀ m μs μs' h l hl hl').mono_alpha hΑ) hσ₀ hlnew₀ hcnew₀ hlen
      (fun k hk => ih k hk Α' hΑ)
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hs ht hd hn hlenV hnone hlen hcomponents ih Α' hΑ
    exact .consVariants hs ht hd hn hlenV hnone hlen (fun k hk => ih k hk Α' hΑ)
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hs ht hd hn hlenV hlen hcomponents ih Α' hΑ
    exact .variantsCons hs ht hd hn hlenV hlen (fun k hk => ih k hk Α' hΑ)
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hs ht hlenτ hcompτ hlen hcomponents hd
      hlenα hn hex hσ htyped ih Α' hΑ
    exact .variantsAdt hs ht hlenτ hcompτ hlen (fun k hk => ih k hk Α' hΑ) hd hlenα hn hex hσ
      (fun k hk hk' => (htyped k hk hk').mono_alpha hΑ)
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih Α' hΑ
    exact .bot hsource htarget (ih Α' hΑ)
      (hforget.mono_alpha hΑ)
      hcompat
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat Α' hΑ
    exact .botBotEmpty hsource htarget hcompat
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih Α' hΑ
    exact .botBotValue hsource htarget hcompat (ih Α' hΑ)
      (hforget.mono_alpha hΑ)
      htype
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih Α' hΑ
    exact .deadMutBorrowValue hsource htarget hα hp hc (ih Α' hΑ)
      (hforget.mono_alpha hΑ) htype
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih Α' hΑ
    exact .deadShrBorrowValue hsource htarget hα hs (ih Α' hΑ)
      (hforget.mono_alpha hΑ) htype
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih Α' hΑ
    exact .mutBorrowDeadRight htarget hdead (ih Α' hΑ) (hforget.mono_alpha hΑ) hpc hcompat
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih Α' hΑ
    exact .shrBorrowDeadRight htarget hdead (ih Α' hΑ) (hforget.mono_alpha hΑ) hcompat
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih Α' hΑ
    exact .virtualMutLoanRight hsource htarget hlive (ih Α' hΑ)
      (hforget.change_alpha_inside)
      (hbase.mono_alpha hΑ)
      (hseq.relax_alpha (alpha_le_of_subset hΑ))
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih Α' hΑ
    exact .fakeMutLoanRight hsource htarget (ih Α' hΑ)
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih Α' hΑ
    have hinsert : (if vis then insert α Α else Α) ⊆
        (if vis then insert α Α' else Α') := by
      cases vis with
      | false => simpa using hΑ
      | true => simpa using Finset.insert_subset_insert α hΑ
    refine .shrLoanRight hsource htarget hfresh hfreshSource ?_
      (ih _ hinsert)
    intro hvis
    obtain ⟨γ, hγ, hγle⟩ := hguard hvis
    exact ⟨γ, hΑ hγ, hγle⟩
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc Α' hΑ
    exact .cyclicMutBorrow hsource htarget hle hp hc
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc Α' hΑ
    exact .pinnedMutBorrow hsource htarget hβ hp hc
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead Α' hΑ
    exact .cyclicMutLoan hsource htarget hle hprefix
      (hseq.relax_alpha (alpha_le_of_subset hΑ)) hdead

/-- Weakening the context with the same live lifetimes keeps the members of `filterLe`. -/
private theorem filterLe_subset_of_le {Γ Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ')
    (hlive : ∀ x, x ∈ Γ.live → x ∈ Γ'.live) (μ : Option Lifetime) (Α : BC.LftSet) :
    BC.LftSet.filterLe Γ μ Α ⊆ BC.LftSet.filterLe Γ' μ Α := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe hle β hβ with h | h
  · exact h
  · obtain ⟨hl, -⟩ := BC.LftSet.mem_filterLe.mp hβ
    cases β with
    | none => exact absurd hl id
    | some b =>
        cases h with
        | dead hdeq hn => cases hdeq; exact absurd (hlive b hl) hn
        | emptyDead hdeq => cases hdeq

/-- LLBCα subtyping is monotone along a context weakening that keeps every live lifetime live
    (`BC.Ctx.Le` alone does not keep liveness, which Subtype-VirtualMutableLoan-Right and the
    `filterLe` indices of the borrow rules read). -/
theorem Subtype.mono_live {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hle : BC.Ctx.Le Γ Γ')
    (hlive : ∀ x, x ∈ Γ.live → x ∈ Γ'.live) :
    Subtype D Δ Γ' Α Λ v v' := by
  have hF := filterLe_subset_of_le hle hlive
  have hfg : ∀ {Α : BC.LftSet} {inside : Bool} {w : Value},
      Forgettable D Δ Γ Α inside w → Forgettable D Δ Γ' Α inside w :=
    fun h => h.mono hle fun η _ hη => hlive η hη
  have hdd : ∀ {a : Option Lifetime}, BC.LftDead Γ a → BC.LftDead Γ' a := hle.lftDead
  apply Subtype.rec (t := hsub)
    (motive := fun Α Λ source target _ => Subtype D Δ Γ' Α Λ source target)
  case fnPtr =>
    intro Α Λ source target f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hs ht hshape hsub
    exact .fnPtr hs ht hshape (BC.Subtype.mono hle hsub)
  case literalValue =>
    intro Α Λ source target lit hs ht
    exact .literalValue hs ht
  case symbolicElim =>
    intro Α Λ source target s lv hs ht
    exact .symbolicElim hs ht
  case symbolicSubtype =>
    intro Α Λ source target s vis lv lv' hs ht hi ih
    exact .symbolicSubtype hs ht ih
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hs ht hi hb ih
    exact .ifThenElse hs ht ih (BC.Subtype.mono hle hb)
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih
    exact .resLoan hs ht (hle.lftLe ha) (hle.lftLe hb) (BC.Subtype.mono hle hp)
      (ih.mono_alpha (hF _ _)) hpre (hseq.mono hle) (fun h => hdd (hd h)) (fun h => hfg (hf h))
      (fun h => BC.Subtype.mono hle (hty h)) (fun h => hdd (hvis h))
  case resBorrow =>
    intro Α Λ source target res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hs ht ha hb hpre hseq hf hd
    exact .resBorrow hs ht (hle.lftLe ha) (hle.lftLe hb) hpre
      ((hseq.mono hle).relax_alpha (alpha_le_of_subset (hF _ _))) (BC.Subtype.mono hle hf)
      (fun h => hdd (hd h))
  case cyclicResLoan =>
    intro Α Λ source target c vis vis' ℓ Α_c β₀ β β' f ts ts' hs ht hb hpre hseq hd
    exact .cyclicResLoan hs ht (hle.lftLe hb) hpre (hseq.mono hle) (fun h => hdd (hd h))
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c β₀ β β' f₀ f f' p ts ts' hs ht hb hpre hf hseq
    exact .cyclicResBorrow hs ht (hle.lftLe hb) hpre (BC.Subtype.mono hle hf)
      ((hseq.mono hle).relax_alpha (alpha_le_of_subset (hF _ _)))
  case activatedResLoan =>
    intro Α Λ source target l l' α α' β β' p p' c c' f f' hs ht hb hd hl hty ih
    exact .activatedResLoan hs ht (BC.Subtype.mono hle hb) (hdd hd) ih (BC.Subtype.mono hle hty)
  case activatedResBorrow =>
    intro Α Λ source target b b' α α' β β' p p' f f' hs ht hb hl hty ih
    exact .activatedResBorrow hs ht (BC.Subtype.mono hle hb) ih (BC.Subtype.mono hle hty)
  case activatedResLoanLeft =>
    intro Α Λ source target l α β p c f hs hf hd hl he ih
    exact .activatedResLoanLeft hs (BC.Forgettable.mono hle hf) (hdd hd) ih he
  case activatedResBorrowLeft =>
    intro Α Λ source target b α β p f hs hd hl he ih
    exact .activatedResBorrowLeft hs (hdd hd) ih he
  case activatedResLoanRight =>
    intro Α Λ source target α β p c f ht hd hpc hcf hs
    exact .activatedResLoanRight ht (hdd hd) hpc hcf (BC.Subtype.mono hle hs)
  case activatedResBorrowRight =>
    intro Α Λ source target α β p f ht hs
    exact .activatedResBorrowRight ht (BC.Subtype.mono hle hs)
  case refl =>
    intro Α Λ source target heq
    exact .refl heq
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact .transRule ih₀₁ ih₁₂
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hβ hp hcur ih
    exact .mutBorrow hsource htarget (hle.lftLe hβ) (BC.Subtype.mono hle hp)
      (ih.mono_alpha (hF _ _))
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hβ hp hc
    exact .deadMutBorrow hsource htarget (hle.lftLe hβ) (BC.Subtype.mono hle hp)
      (BC.Subtype.mono hle hc)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hβ hshared
    exact .shrBorrow hsource htarget (hle.lftLe hβ) (BC.SharedSubtype.mono hle hshared)
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hβ hshared
    exact .deadShrBorrow hsource htarget (hle.lftLe hβ) (BC.SharedSubtype.mono hle hshared)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hβ hprefix hseq hdead
    exact .mutLoan hsource htarget (hle.lftLe hβ) hprefix (hseq.mono hle)
      (fun h => hdd (hdead h))
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hβ hprefix hinner
      hseq hbase hforget ih
    exact .virtualMutLoan hsource htarget (hle.lftLe hβ) hprefix ih (hseq.mono hle)
      (BC.Subtype.mono (hle.kill _) hbase) (hfg hforget)
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hβ hinner ih
    exact .fakeMutLoan hsource htarget (hle.lftLe hβ) ih
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    exact .virtualMutLoanDeadLeft vl hsource (hdd hdead) hlen hfirst hlast
      (fun i hi => ih i hi) htos
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    exact .fakeMutLoanDeadLeft hsource (hdd hdead) ih
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hβ hguard hinner ih
    refine .shrLoan hsource htarget (hle.lftLe hβ) ?_ ih
    intro hvis
    rcases hguard hvis with hdead | ⟨γ, hγ, hγle⟩
    · exact Or.inl (hdd hdead)
    · exact Or.inr ⟨γ, hγ, hle.lftLe hγle⟩
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih
    exact .shrLoanDeadLeft hsource (hdd hdead) ih
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    exact .box hsource htarget ih
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    exact .tuple hsource htarget hlen (fun i hi => ih i hi)
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    refine .adt hsource htarget hshape hshape' hlenτ hcompτ
      (fun xs θ ys θ' hx hy => let h := hargs xs θ ys θ' hx hy; ⟨h.1, BC.Subtype.mono hle h.2⟩)
      hη hφ hζ hex hlen
      (fun k hk => ih k hk) ?_
    intro hcons'
    obtain ⟨T_d, αs', θ'₀, hsome, hfold, hd, hlenα, hnlt, hηl, hhas⟩ := hfields hcons'
    refine ⟨T_d, αs', θ'₀, hsome, hfold, hd, hlenα, hnlt, hηl, ?_⟩
    intro τf hτf k hk hk'
    exact BC.Subtype.mono (hle.kill _) (hhas τf hτf k hk hk')
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hs ht hd hlenτ harity hτs hVV hV' hnone
      hincl hlenμ hμ hσ hlnew hcnew hlen hcomponents ih
    exact .variants hs ht hd hlenτ harity hτs hVV hV' hnone hincl hlenμ
      (fun m μs μs' h l hl hl' => BC.Subtype.mono hle (hμ m μs μs' h l hl hl')) hσ hlnew hcnew
      hlen (fun k hk => ih k hk)
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hs ht hd hn hlenV hnone hlen hcomponents ih
    exact .consVariants hs ht hd hn hlenV hnone hlen (fun k hk => ih k hk)
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hs ht hd hn hlenV hlen hcomponents ih
    exact .variantsCons hs ht hd hn hlenV hlen (fun k hk => ih k hk)
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hs ht hlenτ hcompτ hlen hcomponents hd
      hlenα hn hex hσ htyped ih
    exact .variantsAdt hs ht hlenτ hcompτ hlen (fun k hk => ih k hk) hd hlenα hn hex hσ
      (fun k hk hk' => BC.Subtype.mono hle (htyped k hk hk'))
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    exact .bot hsource htarget ih (hfg hforget) hcompat
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat
    exact .botBotEmpty hsource htarget hcompat
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    exact .botBotValue hsource htarget hcompat ih (hfg hforget) htype
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    exact .deadMutBorrowValue hsource htarget (hle.lftLe hα) (BC.Subtype.mono hle hp)
      (BC.Subtype.mono hle hc) ih (hfg hforget) htype
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    exact .deadShrBorrowValue hsource htarget (hle.lftLe hα) (BC.SharedSubtype.mono hle hs)
      ih (hfg hforget) htype
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    exact .mutBorrowDeadRight htarget (hdd hdead) ih (hfg hforget) hpc hcompat
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    exact .shrBorrowDeadRight htarget (hdd hdead) ih (hfg hforget) hcompat
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hα hinner hforget hbase hseq ih
    exact .virtualMutLoanRight hsource htarget (hlive _ hα) ih (hfg hforget)
      (BC.Subtype.mono (hle.kill _) hbase) (hseq.mono hle)
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    exact .fakeMutLoanRight hsource htarget ih
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    refine .shrLoanRight hsource htarget hfresh hfreshSource ?_ ih
    intro hvis
    obtain ⟨γ, hγ, hγle⟩ := hguard hvis
    exact ⟨γ, hγ, hle.lftLe hγle⟩
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hβ hp hc
    exact .cyclicMutBorrow hsource htarget (hle.lftLe hβ) (BC.Subtype.mono hle hp)
      (BC.Subtype.mono hle hc)
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    exact .pinnedMutBorrow hsource htarget (hle.lftLe hβ) (BC.Subtype.mono hle hp)
      (BC.Subtype.mono hle hc)
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hβ hprefix hseq hdead
    exact .cyclicMutLoan hsource htarget (hle.lftLe hβ) hprefix (hseq.mono hle)
      (fun h => hdd (hdead h))

/-- Subtyping in `Γ ∪ {hidden(Ω), ∅}` gives subtyping in `Γ^Ω` (same live lifetimes, more
    constraints and frozen lifetimes). -/
theorem Subtype.hctx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (h : Subtype D Δ (Γ.extend Ω.hidden []) Α Λ v v') :
    Subtype D Δ (Env.hctx Γ Ω) Α Λ v v' :=
  h.mono_live (Env.extend_le_hctx Γ Ω) fun x hx => (Env.hctx_live_iff Γ Ω x).mpr hx

/-- `subtypedValSequence` is monotone in the enclosing shared-loan set. -/
theorem subtypedValSequence.mono_alpha {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value} {τs : List BC.Ty}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v_f) (hΑ : Α ⊆ Α') :
    subtypedValSequence D Δ Γ Α' Λ v τs v_f := by
  induction τs generalizing Λ v with
  | nil => exact h
  | cons τ τs ih =>
      obtain ⟨v', hsub, hto, hval, hrest⟩ := h
      exact ⟨v', hsub.mono_alpha hΑ, hto, hval, ih hrest⟩

/-- A chain of subtyping steps creates no hidden lifetime (`Subtype.hidden_subset`). -/
theorem SubtypeSteps.hidden_subset {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SubtypeSteps D Δ Γ source target) : ∀ η ∈ target.hidden, η ∈ source.hidden := by
  induction h with
  | refl => exact fun _ hη => hη
  | step hsub => exact hsub.hidden_subset
  | trans _ _ ih₀₁ ih₁₂ => exact fun η hη => ih₀₁ η (ih₁₂ η hη)

/-- Align a well-formedness hypothesis and a subtyping step that carry
    *unrelated* enclosing-shared-loan sets, by relaxing both to their union. -/
private theorem Value.WellFormed.subtypeUnion (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α₀ Α₁ : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α₀ allowDead)
    (hsub : Subtype D Δ Γ Α₁ Λ v v') (hHL : v.HiddenLive Γ) :
    v'.WellFormed D Δ Γ (Α₀ ∪ Α₁) true :=
  Value.WellFormed.subtype hD (hwf.mono_alpha Finset.subset_union_left)
    (hsub.mono_alpha Finset.subset_union_right) hHL

private theorem SubtypeSteps.wellFormed_true (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value}
    (h : SubtypeSteps D Δ Γ v v')
    (hwf : ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true) (hHL : v.HiddenLive Γ) :
    ∃ Α : BC.LftSet, v'.WellFormed D Δ Γ Α true := by
  induction h with
  | refl => exact hwf
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact ⟨Α₀ ∪ Α₁, Value.WellFormed.subtypeUnion hD hwf hsub hHL⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf hHL) (fun η hη => hHL η (h₀₁.hidden_subset η hη))

private theorem SubtypeSteps.sharedSubtype_true {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (h : SubtypeSteps D Δ Γ v v')
    (hwf : ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true) (hHL : v.HiddenLive Γ)
    (hshared : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ v' τ := by
  induction h with
  | refl => exact hshared
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact hshared.subtype hD (hwf.mono_alpha Finset.subset_union_left)
        (hsub.mono_alpha (Α' := Α₀ ∪ Α₁) Finset.subset_union_right) hHL
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (h₀₁.wellFormed_true hD hwf hHL) (fun η hη => hHL η (h₀₁.hidden_subset η hη))
        (ih₀₁ hwf hHL hshared)

/-- Shared-view preservation along a chain of subtyping steps, for a value whose hidden lifetimes
    are live in `Γ` (as for a value read in `Ω`, in `Env.hctx Γ Ω`). -/
theorem SubtypeSteps.sharedSubtype_of_hiddenLive {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value} {τ : BC.Ty} {allowDead : Bool}
    (hD : D.WellFormed)
    (h : SubtypeSteps D Δ Γ v v')
    (hwf : ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α allowDead) (hHL : v.HiddenLive Γ)
    (hshared : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ v' τ :=
  h.sharedSubtype_true hD (hwf.imp fun _ hw => hw.to_allowDead) hHL hshared

/-- Well-formedness along a chain of subtyping steps, for a value whose hidden lifetimes are live
    in `Γ`.

    The index is **existential on both sides**: `SubtypeSteps.step` quantifies
    its own `Α` (a step under a visible shared loan lives at `insert β Α`, one
    under a mutable borrow at `∅`), so no fixed index is preserved by a chain.
    A fixed `∅` would be outright false: `Subtype-SharedLoan-Right` at
    `Α = {some 'a}` relates `42` to `SL false ℓ (some 'a) 42`, which is not
    well formed at `Α = ∅` while `42` is. -/
theorem SubtypeSteps.wellFormed_of_hiddenLive (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {allowDead : Bool} {v v' : Value}
    (h : SubtypeSteps D Δ Γ v v')
    (hwf : ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α allowDead) (hHL : v.HiddenLive Γ) :
    ∃ Α : BC.LftSet, v'.WellFormed D Δ Γ Α true :=
  h.wellFormed_true hD (hwf.imp fun _ hw => hw.to_allowDead) hHL

/-- Lean-only: the result `out'` of a transported place evaluation keeps the well-formedness, the
    live hidden lifetimes and the shared views of the original result `out` (in `Γ`). The
    hidden lifetimes are an input as well as an output: subtyping preserves well-formedness only
    for values whose hidden lifetimes are live (`Value.WellFormed.subtype`). -/
def Value.PlaceKept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (out out' : Value) : Prop :=
  ∀ {Α₀ : BC.LftSet}, out.WellFormed D Δ Γ Α₀ true → out.HiddenLive Γ →
    (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧ out'.HiddenLive Γ ∧
    ∀ {τ : BC.Ty}, SharedSubtypeVT D Δ Γ out τ → SharedSubtypeVT D Δ Γ out' τ

theorem Value.PlaceKept.refl {Δ : TyVarCtx} {Γ : LftCtx} (v : Value) :
    Value.PlaceKept D Δ Γ v v :=
  fun hwf hHL => ⟨⟨_, hwf⟩, hHL, fun hview => hview⟩

theorem Value.PlaceKept.trans {Δ : TyVarCtx} {Γ : LftCtx} {u v w : Value}
    (h : Value.PlaceKept D Δ Γ u v) (h' : Value.PlaceKept D Δ Γ v w) :
    Value.PlaceKept D Δ Γ u w := fun hwf hHL => by
  obtain ⟨⟨_, hwf₁⟩, hHL₁, hs₁⟩ := h hwf hHL
  obtain ⟨hwf₂, hHL₂, hs₂⟩ := h' hwf₁ hHL₁
  exact ⟨hwf₂, hHL₂, fun hs => hs₂ (hs₁ hs)⟩

/-- A chain of subtyping steps keeps place-evaluation results. -/
theorem SubtypeSteps.placeKept (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (h : SubtypeSteps D Δ Γ v v') : Value.PlaceKept D Δ Γ v v' := fun hwf hHL =>
  ⟨h.wellFormed_of_hiddenLive hD ⟨_, hwf⟩ hHL, fun η hη => hHL η (h.hidden_subset η hη),
    fun hview => h.sharedSubtype_of_hiddenLive hD ⟨_, hwf⟩ hHL hview⟩

theorem PlaceEval.rebase
    {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (ρ : Path) :
    ∃ ρ', PlaceEval Γ Ω ρ v P k v' ρ' := by
  induction h generalizing ρ with
  | ifThenElse hv hi ih =>
      obtain ⟨ρ', hi'⟩ := ih (ρ ++ [PathElem.ifThenElse])
      exact ⟨ρ', .ifThenElse hv hi'⟩
  | enterReservedLoan hv hk hi ih =>
      obtain ⟨ρ', hi'⟩ := ih (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterReservedLoan hv hk hi'⟩
  | enterActivatedResLoan hv hi ih =>
      obtain ⟨ρ', hi'⟩ := ih (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterActivatedResLoan hv hi'⟩
  | enterActivatedResBorrow hv hi ih =>
      obtain ⟨ρ', hi'⟩ := ih (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterActivatedResBorrow hv hi'⟩
  | cyclicResBorrow hv hp hc hr hi ih => exact ⟨_, .cyclicResBorrow hv hp hc hr hi⟩
  | base hP hv =>
      exact ⟨ρ, .base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.deref])
      exact ⟨ρ', .derefBox hv hP hinner⟩
  | derefMutBorrow hv hP hallow _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.deref])
      exact ⟨ρ', .derefMutBorrow hv hP hallow hinner⟩
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.deref])
      exact ⟨ρ', .derefPinnedMutBorrow hv hP hallow hinner⟩
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.deref])
      exact ⟨ρ',
        .derefMutBorrowDerefCapa hv hP hk hle hinner⟩
  | derefShrBorrow hv hread hallow hinner ih =>
      exact ⟨_, .derefShrBorrow hv hread hallow hinner⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterSharedLoan hv hk hinner⟩
  | enterVirtualMutLoan hv hallow _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterVirtualMutLoan hv hallow hinner⟩
  | enterFakeMutLoan hv _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterFakeMutLoan hv hinner⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.bot])
      exact ⟨ρ', .enterVirtualBottom hv hinner⟩
  | enterDeadMutBorrow hv _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.bot])
      exact ⟨ρ', .enterDeadMutBorrow hv hinner⟩
  | enterDeadShrBorrow hv _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.bot])
      exact ⟨ρ', .enterDeadShrBorrow hv hinner⟩
  | cyclicMutLoan hv hread hinner ih =>
      /- The environment jump discards the incoming path, exactly as
         `PlaceProj-Deref-SharedBorrow` does. -/
      exact ⟨_, .cyclicMutLoan hv hread hinner⟩
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.field _])
      exact ⟨ρ', .fieldTuple hv hlookup hP hinner⟩

  | fieldAdt hv hlookup hP hinner ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.field _])
      exact ⟨ρ', .fieldAdt hv hlookup hP hinner⟩
  | fieldVariants hv hlookup hP hinner ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [PathElem.field _])
      exact ⟨ρ', .fieldVariants hv hlookup hP hinner⟩

theorem PlaceEval.outputEnvRead
    {Γ : LftCtx} {Ω : Env}
    {π π' ρ : Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hread : EnvRead Ω ρ v) :
    ∃ ρ', EnvRead Ω ρ' v' := by
  induction h generalizing ρ with
  | ifThenElse hv hi ih =>
      subst hv
      exact ih (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hi ih =>
      subst hv
      exact ih (hread.append (.resLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResLoan hv hi ih =>
      subst hv
      exact ih (hread.append (.activatedResLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      exact ih (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
  | cyclicResBorrow hv hp hc hr hi ih =>
      exact ih (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | base hP hv =>
      subst hP
      subst hv
      exact ⟨ρ, hread⟩
  | derefBox hv hP _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefBox rfl rfl (Read.base rfl rfl)))
  | derefMutBorrow hv hP hallow _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefShrBorrow hv hloan hallow hinner ih =>
      exact ih (hloan.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterSharedLoan hv hk _ ih =>
      subst hv
      exact ih (hread.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualMutLoan hv hallow _ ih =>
      subst hv
      exact ih (hread.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
  | enterFakeMutLoan hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualBottom hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.bot rfl rfl (Read.base rfl rfl)))
  | enterDeadMutBorrow hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
  | enterDeadShrBorrow hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
  | cyclicMutLoan hv hread_b _ ih =>
      /- The jump restarts at the matching cyclic mutable borrow's content,
         which is reachable from that borrow through `cycle`. -/
      exact ih (hread_b.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)))
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl)))

  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl)))
  | fieldVariants hv hlookup hP hinner ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl)))

structure Value.SharedLoanTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value},
    Read source Q (.shrLoan vis ℓ α v_inner) →
    UsableSharedLifetime Γ α →
    ∃ (Q' : PathElems) (vis' : Bool) (β : Option Lifetime)
      (v'_inner : Value),
      Read target Q' (.shrLoan vis' ℓ β v'_inner) ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ α β ∧
      SubtypeSteps D Δ Γ v_inner v'_inner

structure Value.SharedBorrowOrigins
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty}
    {β : Option Lifetime} {τ' : BC.Ty},
    Read target Q (.shrBorrow ℓ α₀ τ₀ β τ') →
    ∃ (Q₀ : PathElems) (α : Option Lifetime) (τ : BC.Ty),
      Read source Q₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ'

private theorem Value.SharedBorrowOrigins.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.SharedBorrowOrigins D Δ Γ v := by
  constructor
  intro Q ℓ α₀ τ₀ β τ hread
  exact ⟨Q, β, τ, hread, rfl, .refl, .refl⟩

private theorem Read.of_sameChildren {S T x : Value} {Q : PathElems}
    (hc : ∀ e, S.childAt e = T.childAt e) (hr : Read T Q x) (hne : x ≠ T) : Read S Q x := by
  cases Q with
  | nil => exact absurd (Read.det hr (Read.base rfl rfl)) hne
  | cons e Q =>
      obtain ⟨c, hcT, hr'⟩ := Read.cons_iff.mp hr
      exact Read.cons_iff.mpr ⟨c, (hc e).trans hcT, hr'⟩

private theorem Value.childAt_deadMutBorrow_eq' {α β : Option Lifetime}
    {a b c d a' b' c' d' : BC.Ty} {v? : Option Value} (e : PathElem) :
    (Value.deadMutBorrow α a b c d v?).childAt e =
      (Value.deadMutBorrow β a' b' c' d' v?).childAt e := by
  cases v? with
  | none =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | some w =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem Value.childAt_deadShrBorrow_eq' {α β : Option Lifetime}
    {a b a' b' : BC.Ty} {v? : Option Value} (e : PathElem) :
    (Value.deadShrBorrow α a b v?).childAt e = (Value.deadShrBorrow β a' b' v?).childAt e := by
  cases v? with
  | none =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | some w =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem Value.SharedBorrowOrigins.sameChildren {Δ : TyVarCtx} {Γ : LftCtx}
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ ℓ α₀ τ₀ β τ, Value.shrBorrow ℓ α₀ τ₀ β τ ≠ T) :
    S.SharedBorrowOrigins D Δ Γ T := by
  constructor
  intro Q ℓ α₀ τ₀ β τ hr
  exact (Value.SharedBorrowOrigins.refl (D := D) (Δ := Δ) (Γ := Γ) (v := S)).read
    (hr.of_sameChildren hc (hroot _ _ _ _ _))

private theorem Value.SharedBorrowOrigins.loanLeft {Δ : TyVarCtx} {Γ : LftCtx}
    {source child target : Value}
    (h : child.SharedBorrowOrigins D Δ Γ target)
    (hc : source.childAt .loan = some child) :
    source.SharedBorrowOrigins D Δ Γ target := by
  constructor
  intro Q ℓ α₀ p β f hr
  obtain ⟨Q₀, α, τ, hr₀, hb, hl, hs⟩ := h.read hr
  exact ⟨.loan :: Q₀, α, τ, Read.cons_iff.mpr ⟨child, hc, hr₀⟩,
    by simpa [PathElems.branches, List.filterMap_cons, PathElem.branch?] using hb, hl, hs⟩

private theorem Value.SharedBorrowOrigins.loanRight {Δ : TyVarCtx} {Γ : LftCtx}
    {source child target : Value}
    (h : source.SharedBorrowOrigins D Δ Γ child)
    (hn : ∀ ℓ α₀ p β f, target ≠ .shrBorrow ℓ α₀ p β f)
    (hc : ∀ e c, target.childAt e = some c → e = .loan ∧ c = child) :
    source.SharedBorrowOrigins D Δ Γ target := by
  constructor
  intro Q ℓ α₀ p β f hr
  cases Q with
  | nil => exact (hn _ _ _ _ _ (hr.det (.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, he, hinner⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hc e c he
      obtain ⟨Q₀, α, τ, hr₀, hb, hl, hs⟩ := h.read hinner
      exact ⟨Q₀, α, τ, hr₀,
        by simpa [PathElems.branches, List.filterMap_cons, PathElem.branch?] using hb, hl, hs⟩

private theorem Value.SharedBorrowOrigins.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.SharedBorrowOrigins D Δ Γ v₁)
    (h₁₂ : v₁.SharedBorrowOrigins D Δ Γ v₂) :
    v₀.SharedBorrowOrigins D Δ Γ v₂ := by
  constructor
  intro Q₂ ℓ α₀ τ₀ γ τ₂ hread₂
  obtain ⟨Q₁, β, τ₁, hread₁, hbranches₁₂,
      hγβ, hsub₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, α, τ, hread₀, hbranches₀₁,
      hβα, hsub₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, α, τ, hread₀,
    hbranches₀₁.trans hbranches₁₂,
    .trans hγβ hβα,
    BC.SubtypeM.trans hsub₀₁ hsub₁₂⟩

theorem Value.SharedBorrowOrigins.chain {Δ : TyVarCtx}
    {Γ : LftCtx}
    {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.SharedBorrowOrigins D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.SharedBorrowOrigins D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.SharedBorrowOrigins D Δ Γ
        (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.SharedBorrowOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.SharedBorrowOrigins.trans (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.SharedLoanTargets.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.SharedLoanTargets D Δ Γ v := by
  constructor
  intro Q vis ℓ α v_inner hread husable
  exact ⟨Q, vis, α, v_inner, hread, rfl,
    .refl, .refl⟩

private theorem Value.SharedLoanTargets.sameChildren {Δ : TyVarCtx} {Γ : LftCtx}
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ vis ℓ α w, Value.shrLoan vis ℓ α w ≠ S) :
    S.SharedLoanTargets D Δ Γ T := by
  constructor
  intro Q vis ℓ α w hr husable
  exact (Value.SharedLoanTargets.refl (D := D) (Δ := Δ) (Γ := Γ) (v := T)).read
    (hr.of_sameChildren (fun e => (hc e).symm) (hroot _ _ _ _)) husable

private theorem Value.SharedLoanTargets.loanRight {Δ : TyVarCtx} {Γ : LftCtx}
    {source child target : Value}
    (h : child.SharedLoanTargets D Δ Γ target)
    (hn : ∀ vis ℓ α v, source ≠ .shrLoan vis ℓ α v)
    (hc : ∀ e c, source.childAt e = some c → e = .loan ∧ c = child) :
    source.SharedLoanTargets D Δ Γ target := by
  constructor
  intro Q vis ℓ α v hr hu
  cases Q with
  | nil => exact (hn _ _ _ _ (hr.det (.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, he, hinner⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hc e c he
      obtain ⟨Q', vis', β, v', hr', hb, hl, hs⟩ := h.read hinner hu
      exact ⟨Q', vis', β, v', hr',
        by simpa [PathElems.branches, List.filterMap_cons, PathElem.branch?] using hb, hl, hs⟩

private theorem Value.SharedLoanTargets.loanLeft {Δ : TyVarCtx} {Γ : LftCtx}
    {source child target : Value}
    (h : source.SharedLoanTargets D Δ Γ child)
    (hc : target.childAt .loan = some child) :
    source.SharedLoanTargets D Δ Γ target := by
  constructor
  intro Q vis ℓ α v hr hu
  obtain ⟨Q', vis', β, v', hr', hb, hl, hs⟩ := h.read hr hu
  exact ⟨.loan :: Q', vis', β, v', Read.cons_iff.mpr ⟨child, hc, hr'⟩,
    by simpa [PathElems.branches, List.filterMap_cons, PathElem.branch?] using hb, hl, hs⟩

private theorem Value.SharedLoanTargets.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.SharedLoanTargets D Δ Γ v₁)
    (h₁₂ : v₁.SharedLoanTargets D Δ Γ v₂) :
    v₀.SharedLoanTargets D Δ Γ v₂ := by
  constructor
  intro Q vis ℓ α v_inner hread husable
  obtain ⟨Q₁, vis₁, β, v₁Inner, hread₁,
      hbranches₀₁, hαβ, hsteps₀₁⟩ :=
    h₀₁.read hread husable
  obtain ⟨Q₂, vis₂, γ, v₂Inner, hread₂,
      hbranches₁₂, hβγ, hsteps₁₂⟩ :=
    h₁₂.read hread₁ (husable.trans hαβ)
  exact ⟨Q₂, vis₂, γ, v₂Inner, hread₂,
    hbranches₁₂.trans hbranches₀₁,
    .trans hαβ hβγ, .trans hsteps₀₁ hsteps₁₂⟩

theorem Value.SharedLoanTargets.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.SharedLoanTargets D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.SharedLoanTargets D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.SharedLoanTargets D Δ Γ
        (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.SharedLoanTargets.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.SharedLoanTargets.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

/-- The three index moves that `LLBCA.Subtype`'s shared-loan rules perform on
    the payload's well-formedness index, in terms of
    `Value.WellFormed.change_alpha`. They are stated at `allowDead = true`
    because that is where the motives of this file's inductions live; the
    `Α = ∅` witness that stops them at `false` is
    `SL true ℓ none (SL false ℓ' none 42)` (`CAMPAIGN-STATE.md` §2.3). -/
private theorem shrLoan_alpha_cases {Α : BC.LftSet} {vis : Bool}
    {α γ : Option Lifetime} (hγ : γ ∈ (if vis then insert α Α else Α)) :
    γ = α ∨ γ ∈ Α := by
  cases vis with
  | false => exact Or.inr (by simpa using hγ)
  | true =>
      have hmem : γ ∈ insert α Α := by simpa using hγ
      exact Finset.mem_insert.mp hmem

/-- `Subtype-SharedLoan`: the payload moves from the source loan's index to the
    target loan's. -/
private theorem wf_shrLoan_step {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead vis vis' : Bool} {α β : Option Lifetime} {v : Value}
    (hle : BC.LftLe Γ α β)
    (hguard : vis' = false → BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ)
    (hwf : v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead)
    (hHL : v.HiddenLive Γ) :
    v.WellFormed D Δ Γ (if vis' then insert β Α else Α) allowDead := by
  refine hwf.change_alpha ?_ hHL
  intro γ hγ
  rcases shrLoan_alpha_cases hγ with rfl | hγΑ
  · cases vis' with
    | true =>
        exact Or.inr ⟨β, by simp, hle⟩
    | false =>
        rcases hguard rfl with hdead | ⟨δ, hδ, hδle⟩
        · exact Or.inl (BC.LftDead.leDead hdead hle)
        · exact Or.inr ⟨δ, by simpa using hδ, BC.LftLe.trans hle hδle⟩
  · cases vis' with
    | true => exact Or.inr ⟨γ, by simp [hγΑ], .refl⟩
    | false => exact Or.inr ⟨γ, by simpa using hγΑ, .refl⟩

/-- `Subtype-SharedLoan-Dead-Left`: a dead loan is dropped, so its lifetime
    leaves the index. -/
private theorem wf_shrLoan_drop {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead vis : Bool} {α : Option Lifetime} {v : Value}
    (hdead : BC.LftDead Γ α)
    (hwf : v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead)
    (hHL : v.HiddenLive Γ) :
    v.WellFormed D Δ Γ Α allowDead := by
  refine hwf.change_alpha ?_ hHL
  intro γ hγ
  rcases shrLoan_alpha_cases hγ with rfl | hγΑ
  · exact Or.inl hdead
  · exact Or.inr ⟨γ, hγΑ, .refl⟩

/-- `Subtype-SharedLoan-Right`: a fresh loan is introduced above the payload,
    which only grows the index. -/
private theorem wf_shrLoan_intro {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {vis : Bool} {allowDead : Bool} {α : Option Lifetime} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead := by
  cases vis with
  | false => simpa using hwf
  | true => simpa using hwf.mono_alpha (Finset.subset_insert α Α)

theorem Subtype.sharedBorrowOrigins (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γ) :
    v.SharedBorrowOrigins D Δ Γ v' := by
  have hwf : v.WellFormed D Δ Γ Α true := hwf.to_allowDead
  have hHL' := hHL
  clear hHL
  revert hwf hHL'
  apply Subtype.rec (t := hsub)
    (motive := fun Α _ source target _ =>
      source.WellFormed D Δ Γ Α true → source.HiddenLive Γ →
        source.SharedBorrowOrigins D Δ Γ target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ τ₀ β τ hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih hw hHLS
    constructor
    intro Q ℓ α₀ τ₀ β τ hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q₀, α, τ', hr₀, hb, hl, hs⟩ := (ih hw.1 hHLS).read hi
    exact ⟨.ifThenElse :: Q₀, α, τ', .ifThenElse rfl rfl hr₀, hb, hl, hs⟩
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih hwfS hHLS
    subst hs; subst ht
    apply ((ih hwfS.2.2.2.1 hHLS).loanLeft rfl).loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case resBorrow =>
    intro Α Λ source target res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hs ht ha hb hp hseq hf hres
        hwfS hHLS
    subst ht
    constructor
    intro Q ℓ' α₀' p' β' f' hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c β₀ β β' f₀ f f' p ts ts' hs ht hb hp hf hseq hwfS hHLS
    subst ht
    constructor
    intro Q ℓ' α₀' p' β' f' hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  case cyclicResLoan =>
    intro Α Λ source target c vis vis' ℓ Α_c β₀ β β' f ts ts' hs ht hb hp hseq hd hwfS hHLS
    subst hs; subst ht
    apply (Value.SharedBorrowOrigins.refl (v := c)).loanLeft rfl |>.loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoan =>
    intro Α Λ source target l l' α α' β β' p p' c c' f f' hs ht hb hd hl hty ih hwfS hHLS
    subst hs; subst ht
    apply ((ih hwfS.2.2.1 hHLS).loanLeft rfl).loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrow =>
    intro Α Λ source target b b' α α' β β' p p' f f' hs ht hb hl hty ih hwfS hHLS
    subst hs; subst ht
    apply ((ih hwfS.2.1 hHLS).loanLeft rfl).loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoanLeft =>
    intro Α Λ source target l α β p c f hs hf hd hl he ih hwfS hHLS
    subst hs
    exact (ih hwfS.2.2.1 hHLS).loanLeft rfl
  case activatedResBorrowLeft =>
    intro Α Λ source target b α β p f hs hd hl he ih hwfS hHLS
    subst hs
    exact (ih hwfS.2.1 hHLS).loanLeft rfl
  case activatedResLoanRight =>
    intro Α Λ source target α β p c f ht hd hpc hcf hs hwfS hHLS
    subst ht
    apply Value.SharedBorrowOrigins.refl.loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrowRight =>
    intro Α Λ source target α β p f ht hs hwfS hHLS
    subst ht
    apply Value.SharedBorrowOrigins.refl.loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case refl =>
    intro Α Λ source target heq hwfS hHLS
    subst target
    exact Value.SharedBorrowOrigins.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwfS hHLS
    exact (ih₀₁ hwfS hHLS).trans
      (ih₁₂ (Value.WellFormed.subtype hD hwfS h₀₁ hHLS)
        (fun η hη => hHLS η (h₀₁.hidden_subset η hη)))
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS.2.2.2.1 hHLS
    constructor
    intro Q k γ₀ τ₀ δ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, γ, σ, hread₀, hbranches,
                hδγ, hsub⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, γ, σ,
              Read.derefMutBorrow rfl rfl hread₀,
              hbranches, hδγ, hsub⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc hwfS hHLS
    subst source
    subst target
    exact Value.SharedBorrowOrigins.sameChildren
      (fun e => Value.childAt_deadMutBorrow_eq' e) (fun _ _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hwfS hHLS
    subst source
    subst target
    constructor
    intro Q k γ₀ σ₀ δ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hk hγ₀ hσ₀ hδ hσ
        subst_vars
        exact ⟨[], α, τ, Read.base rfl rfl,
          rfl, hle, hshared⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared hwfS hHLS
    subst source
    subst target
    exact Value.SharedBorrowOrigins.sameChildren
      (fun e => Value.childAt_deadShrBorrow_eq' e) (fun _ _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hwfS hHLS
    subst source
    subst target
    constructor
    intro Q k γ₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS.1 hHLS
    constructor
    intro Q ℓ γ₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, σ,
              Read.virtualMutLoan rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ γ₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, σ,
              Read.fakeMutLoan rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hwfS hHLS
    subst source
    have hHLChain : ∀ i (hi : i < vl.length), vl[i].HiddenLive Γ := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hHLS
      | succ i ihi =>
          intro hi η hη
          exact ihi (by omega) η ((hsubs i (by omega)).hidden_subset η hη)
    have hwfChain : ∀ i (hi : i < vl.length),
        vl[i].WellFormed D Δ Γ Α true := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hwfS.1
      | succ i ihi =>
          intro hi
          exact Value.WellFormed.subtype hD (ihi (by omega))
            (hsubs i (by omega)) (hHLChain i (by omega))
    have ih := fun i hi => ih i hi (hwfChain i (by omega)) (hHLChain i (by omega))
    constructor
    intro Q ℓ γ₀ τ₀ γ τ hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD
        (R := fun a b =>
          a.SharedBorrowOrigins D Δ Γ b)
        hlen hfirst hlast ih
    have hchain : inner.SharedBorrowOrigins D Δ Γ target :=
      Value.SharedBorrowOrigins.chain hfirst' hlast' ih'
    obtain ⟨Q₀, δ, σ, hread₀, hbranches,
        hγδ, hsub⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, δ, σ,
      Read.virtualMutLoan rfl rfl hread₀,
      hbranches, hγδ, hsub⟩
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih hwfS hHLS
    subst source
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    obtain ⟨Q₀, δ, σ, hread₀, hbranches,
        hγδ, hsub⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ, σ,
      Read.fakeMutLoan rfl rfl hread₀,
      hbranches, hγδ, hsub⟩
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' k α β
      hsource htarget hle hguard hinner ih hwfS hHLS
    subst source
    subst target
    have ih := ih (wf_shrLoan_step hle hguard hwfS.2 hHLS) hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, σ,
              Read.shrLoan rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis k α
      hsource hdead hinner ih hwfS hHLS
    subst source
    have ih := ih (wf_shrLoan_drop hdead hwfS.2 hHLS) hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    obtain ⟨Q₀, δ, σ, hread₀, hbranches,
        hγδ, hsub⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ, σ,
      Read.shrLoan rfl rfl hread₀,
      hbranches, hγδ, hsub⟩
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ, σ,
              Read.derefBox rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih hwfS hHLS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS i (by omega))
      (fun η hη => hHLS η (Values.mem_hidden_of_getElem (by omega) hη))
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih hwfS hHLS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.adt_values i (by omega))
      (fun η hη => hHLS η (List.mem_append_right _ (Values.mem_hidden_of_getElem (by omega) hη)))
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ
      hsource htarget hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih hwfS hHLS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.2.2 i (by omega))
      (fun η hη => hHLS η (Values.mem_hidden_of_getElem (by omega) hη))
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hnone hlen hcomponents ih hwfS hHLS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.adt_values i (by omega))
      (fun η hη => hHLS η (Values.mem_hidden_of_getElem (by omega) hη))
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hlen hcomponents ih hwfS hHLS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.2.2 i (by omega))
      (fun η hη => hHLS η (Values.mem_hidden_of_getElem (by omega) hη))
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V
      hsource htarget hlenτ hcompτ hlen hcomponents hd hlenα hn hex hσ htyped ih hwfS hHLS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.2.2 i (by omega))
      (fun η hη => hHLS η (Values.mem_hidden_of_getElem (by omega) hη))
    constructor
    intro Q ℓ α₀ τ₀ γ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih hwfS hHLS
    subst target
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ'
      htarget hdead hinner hforget hcompat ih hwfS hHLS
    subst target
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat hwfS hHLS
    subst source
    subst target
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS.2.2.1 hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, δ, σ,
              Read.bot rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS.2.2.2.2.2.2.2.2.2 hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, δ, σ,
              Read.deadMutBorrow rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS.2.2.2.2.2.2 hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, δ, σ,
              Read.deadShrBorrow rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih hwfS hHLS
    subst source
    subst target
    have ih := ih hwfS hHLS
    constructor
    intro Q ℓ α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih hwfS hHLS
    subst source
    subst target
    have ih := ih (wf_shrLoan_intro hwfS) hHLS
    constructor
    intro Q k α₀ τ₀ γ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc hwfS hHLS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedBorrowOrigins D Δ Γ v_c v_c :=
      Value.SharedBorrowOrigins.refl
    constructor
    intro Q k γ₀ τ₀ δ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, γ, σ, hread₀, hbranches,
                hδγ, hsub⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q₀, γ, σ,
              Read.cyclicMutBorrow rfl rfl hread₀,
              by simp [hbranches], hδγ, hsub⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc hwfS hHLS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedBorrowOrigins D Δ Γ v_c v_c :=
      Value.SharedBorrowOrigins.refl
    constructor
    intro Q k γ₀ τ₀ δ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, γ, σ, hread₀, hbranches,
                hδγ, hsub⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, γ, σ,
              Read.pinnedMutBorrow rfl rfl hread₀,
              by simp [hbranches], hδγ, hsub⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hwfS hHLS
    subst source
    subst target
    constructor
    intro Q k γ₀ τ₀ δ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

theorem Subtype.sharedBorrowOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v')
    {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty}
    {β : Option Lifetime} {τ' : BC.Ty}
    (hread : Read v' Q (.shrBorrow ℓ α₀ τ₀ β τ')) (hHL : v.HiddenLive Γ) :
    ∃ (Q₀ : PathElems) (α : Option Lifetime) (τ : BC.Ty),
      Read v Q₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ' :=
  (hsub.sharedBorrowOrigins hD hwf hHL).read hread

private theorem Read.sharedLoan_mem_loanSet
    {v : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : Read v Q (.shrLoan vis ℓ α v_inner)) :
    ℓ ∈ v.loanSet := by
  have hmem := hread.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hmem

theorem Subtype.sharedLoanTargets {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.SharedLoanTargets D Δ Γ v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ =>
      source.SharedLoanTargets D Δ Γ target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q vis ℓ α c hr hu
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih
    constructor
    intro Q vis ℓ α c hr hu
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q', vis', β, c', hr', hb, hl, hs⟩ := ih.read hi hu
    exact ⟨.ifThenElse :: Q', vis', β, c', .ifThenElse rfl rfl hr', hb, hl, hs⟩
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih
    subst hs; subst ht
    apply (ih.loanLeft rfl).loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case resBorrow =>
    intro Α Λ source target res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hs ht ha hb hp hseq hf hres
    subst hs
    constructor
    intro Q vis ℓ' β' c hr hu
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c β₀ β β' f₀ f f' p ts ts' hs ht hb hp hf hseq
    subst hs
    constructor
    intro Q vis ℓ' β' c hr hu
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  case cyclicResLoan =>
    intro Α Λ source target c vis vis' ℓ Α_c β₀ β β' f ts ts' hs ht hb hp hseq hd
    subst hs; subst ht
    apply (Value.SharedLoanTargets.refl (v := c)).loanLeft rfl |>.loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoan =>
    intro Α Λ source target l l' α α' β β' p p' c c' f f' hs ht hb hd hl hty ih
    subst hs; subst ht
    apply (ih.loanLeft rfl).loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrow =>
    intro Α Λ source target b b' α α' β β' p p' f f' hs ht hb hl hty ih
    subst hs; subst ht
    apply (ih.loanLeft rfl).loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoanLeft =>
    intro Α Λ source target l α β p c f hs hf hd hl he ih
    subst hs
    apply ih.loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrowLeft =>
    intro Α Λ source target b α β p f hs hd hl he ih
    subst hs
    apply ih.loanRight
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoanRight =>
    intro Α Λ source target α β p c f ht hd hpc hcf hs
    subst ht
    exact Value.SharedLoanTargets.refl.loanLeft rfl
  case activatedResBorrowRight =>
    intro Α Λ source target α β p f ht hs
    subst ht
    exact Value.SharedLoanTargets.refl.loanLeft rfl
  case refl =>
    intro Α Λ source target heq
    subst target
    exact Value.SharedLoanTargets.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.deref :: Q', visO, δ, v'_inner,
              Read.derefMutBorrow rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc
    subst source
    subst target
    exact Value.SharedLoanTargets.sameChildren
      (fun e => Value.childAt_deadMutBorrow_eq' e) (fun _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared
    subst source
    subst target
    exact Value.SharedLoanTargets.sameChildren
      (fun e => Value.childAt_deadShrBorrow_eq' e) (fun _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.loan :: Q', visO, δ, v'_inner,
              Read.virtualMutLoan rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.loan :: Q', visO, δ, v'_inner,
              Read.fakeMutLoan rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨hfirst', hlast', ih'⟩ :=
              listChain_getD
                (R := fun a b =>
                  a.SharedLoanTargets D Δ Γ b)
                hlen hfirst hlast ih
            have hchain : inner.SharedLoanTargets D Δ Γ target :=
              Value.SharedLoanTargets.chain hfirst' hlast' ih'
            exact hchain.read (Q := Q) hread husable
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread husable
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih
    subst source
    subst target
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hvis hk hγ hvalue
        subst_vars
        exact ⟨[], vis', β, inner', Read.base rfl rfl,
          rfl, hle, .step hinner⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.loan :: Q', visO, δ, v'_inner,
              Read.shrLoan rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hvis hk hγ hvalue
        subst_vars
        exact (husable.not_dead hdead).elim
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ih.read (Q := Q) hread husable
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.deref :: Q', visO, δ, v'_inner,
              Read.derefBox rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', visO, δ, v'_inner,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', visO, δ, v'_inner,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ
      hsource htarget hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', visO, δ, v'_inner,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hnone hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', visO, δ, v'_inner,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', visO, δ, v'_inner,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V
      hsource htarget hlenτ hcompτ hlen hcomponents hd hlenα hn hex hσ htyped ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', visO, δ, v'_inner,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    obtain ⟨Q', visO, δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.bot :: Q', visO, δ, v'_inner,
      Read.bot rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case mutBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    obtain ⟨Q', visO, δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.bot :: Q', visO, δ, v'_inner,
      Read.deadMutBorrow rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case shrBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    obtain ⟨Q', visO, δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.bot :: Q', visO, δ, v'_inner,
      Read.deadShrBorrow rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.bot :: Q', visO, δ, v'_inner,
              Read.bot rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.bot :: Q', visO, δ, v'_inner,
              Read.deadMutBorrow rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.bot :: Q', visO, δ, v'_inner,
              Read.deadShrBorrow rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    obtain ⟨Q', visO, δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.loan :: Q', visO, δ, v'_inner,
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q visR ℓ γ v_inner hread husable
    obtain ⟨Q', visO, δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.loan :: Q', visO, δ, v'_inner,
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    subst source
    subst target
    constructor
    intro Q visR k γ v_inner hread husable
    obtain ⟨Q', visO, δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.loan :: Q', visO, δ, v'_inner,
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedLoanTargets D Δ Γ v_c v_c :=
      Value.SharedLoanTargets.refl
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.cycle :: Q', visO, δ, v'_inner,
              Read.cyclicMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedLoanTargets D Δ Γ v_c v_c :=
      Value.SharedLoanTargets.refl
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', visO, δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.deref :: Q', visO, δ, v'_inner,
              Read.pinnedMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q visR k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

structure Value.PlaceEvalTargetsSameEnv
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (source target : Value) : Prop where
  eval : ∀ {π π_out : Path} {P : Projs}
    {capa : Capa} {out : Value},
    PlaceEval Γ Ω π source P capa out π_out →
    (capa = .immut ∨ ∃ α, capa = .deref α) →
    ∀ pre' : Path,
      ∃ out' π',
        PlaceEval Γ Ω pre' target P capa out' π' ∧
        SubtypeSteps D Δ Γ out out'

private theorem Subtype.placeEvalTargets_sameEnv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.PlaceEvalTargetsSameEnv D Δ Γ Ω v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ =>
      source.PlaceEvalTargetsSameEnv D Δ Γ Ω target)
  case literalValue =>
    intro Α Λ source target lit hs ht
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.literalValue (Α := Α) (Λ := Λ) rfl rfl)⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv
    | enterFakeMutLoan hv | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv
    | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv
    | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  case fnPtr =>
    intro Α Λ source target f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hs ht hshape hsub
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.fnPtr (Α := Α) (Λ := Λ) rfl rfl hshape hsub)⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv
    | enterFakeMutLoan hv | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv
    | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv
    | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  case symbolicElim =>
    intro Α Λ source target s lv hs ht
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.symbolicElim (Α := Α) (Λ := Λ) rfl rfl)⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv
    | enterFakeMutLoan hv | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv
    | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv
    | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  case symbolicSubtype =>
    intro Α Λ source target s vis lv lv' hs ht hi ih
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.symbolicSubtype rfl rfl hi)⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv
    | enterFakeMutLoan hv | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv
    | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv
    | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hs ht hi hb ih
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.ifThenElse rfl rfl hi hb)⟩
    | ifThenElse hv he =>
        cases hv
        obtain ⟨out', π', he', ht⟩ := ih.eval he hcap (pre' ++ [PathElem.ifThenElse])
        exact ⟨out', π', .ifThenElse rfl he', ht⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv
    | enterFakeMutLoan hv | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv
    | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv
    | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl,
          .step (.resLoan (Α := Α) rfl rfl ha hb hp hc hpre hseq hd hf hty hvis)⟩
    | enterReservedLoan hv hk hi =>
        cases hv
        obtain ⟨out', π', hi', ht⟩ := ih.eval hi hcap (pre' ++ [PathElem.loan])
        exact ⟨out', π', .enterReservedLoan rfl hk hi', ht⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterActivatedResLoan hv
    | enterActivatedResBorrow hv | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv
        | fieldVariants hv
    | ifThenElse hv => cases hv
  case resBorrow =>
    intro Α Λ source target res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hs ht ha hb hp hseq hf hres
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl,
          .step (.resBorrow (Α := Α) (Λ := Λ) rfl rfl ha hb hp hseq hf hres)⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
    | enterActivatedResBorrow hv | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv
        | fieldVariants hv
    | ifThenElse hv => cases hv
  case cyclicResLoan =>
    intro Α Λ source target c vis vis' ℓ Α_c β₀ β β' f ts ts' hs ht hb hp hseq hd
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl,
          .step (.cyclicResLoan (Α := Α) (Λ := Λ) rfl rfl hb hp hseq hd)⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
    | enterActivatedResBorrow hv | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv
        | fieldVariants hv
    | ifThenElse hv => cases hv
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c β₀ β β' f₀ f f' p ts ts' hs ht hb hp hf hseq
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl,
          .step (.cyclicResBorrow (Α := Α) (Λ := Λ) rfl rfl hb hp hf hseq)⟩
    | cyclicResBorrow hv hP hcap hr hi =>
        cases hv
        exact ⟨out, _, .cyclicResBorrow rfl hP hcap hr hi, .refl⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
    | enterActivatedResBorrow hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
        | ifThenElse hv => cases hv
  case activatedResLoan =>
    intro Α Λ source target l l' α α' β β' p p' c c' f f' hs ht hb hd hl hty ih
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.activatedResLoan rfl rfl hb hd hl hty)⟩
    | enterActivatedResLoan hv hi =>
        cases hv
        obtain ⟨out', π', hi', ht⟩ := ih.eval hi hcap (pre' ++ [PathElem.loan])
        exact ⟨out', π', .enterActivatedResLoan rfl hi', ht⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv
    | enterActivatedResBorrow hv | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv
        | fieldVariants hv
    | ifThenElse hv => cases hv
  case activatedResBorrow =>
    intro Α Λ source target b b' α α' β β' p p' f f' hs ht hb hl hty ih
    subst hs; subst ht
    constructor
    intro π π_out P capa out he hcap pre'
    cases he with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.activatedResBorrow rfl rfl hb hl hty)⟩
    | enterActivatedResBorrow hv hi =>
        cases hv
        obtain ⟨out', π', hi', ht⟩ := ih.eval hi hcap (pre' ++ [PathElem.loan])
        exact ⟨out', π', .enterActivatedResBorrow rfl hi', ht⟩
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
    | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
        | ifThenElse hv => cases hv
  case activatedResLoanLeft =>
    intro Α Λ source target l α β p c f hs hf hd hl he ih
    subst hs
    constructor
    intro π π_out P capa out hpe hcap pre'
    cases hpe with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.activatedResLoanLeft rfl hf hd hl he)⟩
    | enterActivatedResLoan hv hi =>
        cases hv
        exact ih.eval hi hcap pre'
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv
    | enterActivatedResBorrow hv | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv
        | fieldVariants hv
    | ifThenElse hv => cases hv
  case activatedResBorrowLeft =>
    intro Α Λ source target b α β p f hs hd hl he ih
    subst hs
    constructor
    intro π π_out P capa out hpe hcap pre'
    cases hpe with
    | base hP ho =>
        subst hP; subst ho
        exact ⟨_, pre', .base rfl rfl, .step (.activatedResBorrowLeft rfl hd hl he)⟩
    | enterActivatedResBorrow hv hi =>
        cases hv
        exact ih.eval hi hcap pre'
    | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
    | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
        | ifThenElse hv => cases hv
  case activatedResLoanRight =>
    intro Α Λ source target α β p c f ht hd hpc hcf hs
    subst ht
    constructor
    intro π π_out P capa out hpe hcap pre'
    obtain ⟨π', hpe'⟩ := hpe.rebase (pre' ++ [PathElem.loan])
    exact ⟨out, π', .enterActivatedResLoan rfl hpe', .refl⟩
  case activatedResBorrowRight =>
    intro Α Λ source target α β p f ht hs
    subst ht
    constructor
    intro π π_out P capa out hpe hcap pre'
    obtain ⟨π', hpe'⟩ := hpe.rebase (pre' ++ [PathElem.loan])
    exact ⟨out, π', .enterActivatedResBorrow rfl hpe', .refl⟩
  case refl =>
    intro Α Λ source target heq
    constructor
    intro π π_out P capa out
      hpe hcap pre'
    subst target
    obtain ⟨π', hpe'⟩ := hpe.rebase pre'
    exact ⟨out, π', hpe', .refl⟩
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    constructor
    intro π π_out P capa out hpe hcap pre'
    obtain ⟨out₁, π₁, hpe₁, hsteps₀₁⟩ :=
      ih₀₁.eval hpe hcap pre'
    obtain ⟨out₂, π₂, hpe₂, hsteps₁₂⟩ :=
      ih₁₂.eval hpe₁ hcap pre'
    exact ⟨out₂, π₂, hpe₂,
      .trans hsteps₀₁ hsteps₁₂⟩
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.mutBorrow (Α := Α) rfl rfl hle hp hcur)⟩
    | derefMutBorrow hv hP hallow hinner =>
        injection hv with hℓ hα₀ hα hτp hvc
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinner hcap (pre' ++ [PathElem.deref])
        exact ⟨out', π', .derefMutBorrow rfl rfl hallow hpe',
          hsteps⟩
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv hP hk hα₀le hinner =>
        injection hv with hℓ hα₀ hα hτp hvc
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinner hcap (pre' ++ [PathElem.deref])
        exact ⟨out', π',
          .derefMutBorrowDerefCapa rfl rfl rfl hα₀le hpe',
          hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.deadMutBorrow (Α := Α) (Λ := Λ)
            rfl rfl hle hp hc)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv hinner =>
        cases hv
        obtain ⟨ρ', h'⟩ := hinner.rebase (pre' ++ [PathElem.bot])
        exact ⟨_, ρ', .enterDeadMutBorrow rfl h', .refl⟩
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.shrBorrow (Α := Α) (Λ := Λ)
            rfl rfl hle hshared)⟩
    | derefShrBorrow hv hloan hallow hinner =>
        injection hv with hℓ hα₀ hτ₀ hα hτ
        subst_vars
        exact ⟨out, π_out,
          .derefShrBorrow rfl hloan hallow hinner, .refl⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.deadShrBorrow (Α := Α) (Λ := Λ)
            rfl rfl hle hshared)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadShrBorrow hv hinner =>
        cases hv
        obtain ⟨ρ', h'⟩ := hinner.rebase (pre' ++ [PathElem.bot])
        exact ⟨_, ρ', .enterDeadShrBorrow rfl h', .refl⟩
    | enterDeadMutBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.mutLoan (Λ := Λ)
            rfl rfl hle hprefix hseq hdead)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.virtualMutLoan rfl rfl hle hprefix
            hinner hseq hbase hforget)⟩
    | enterVirtualMutLoan hv hallow hinnerPe =>
        injection hv with hα₀ hα hinner hτf hτs
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [PathElem.loan])
        exact ⟨out', π',
          .enterVirtualMutLoan rfl hallow hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.fakeMutLoan rfl rfl hle hinner)⟩
    | enterFakeMutLoan hv hinnerPe =>
        injection hv with hα hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [PathElem.loan])
        exact ⟨out', π',
          .enterFakeMutLoan rfl hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    let n := (τ_f :: τs).length
    have hfirst' := hfirst
    have hlast' := hlast
    subst source
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.virtualMutLoanDeadLeft vl rfl hdead
            hlen hfirst hlast hsubs htos)⟩
    | enterVirtualMutLoan hv hallow hinnerPe =>
        injection hv with hα₀ hα hinner hτf hτs
        subst_vars
        have hinnerPe0 :
            PlaceEval Γ Ω (π ++ [PathElem.loan])
              vl[0]
              P capa out π_out := by
          simpa [hfirst'] using hinnerPe
        have htransport : ∀ i, i ≤ n →
            (hiVl : i < vl.length) →
            ∀ {π π_out : Path} {out : Value},
              PlaceEval Γ Ω π vl[0]
                P capa out π_out →
              ∀ pre' : Path,
                ∃ out' π',
                  PlaceEval Γ Ω pre'
                    vl[i] P capa out' π' ∧
                  SubtypeSteps D Δ Γ out out' := by
          intro i hi hiVl
          induction i with
          | zero =>
              intro π π_out out hpe pre'
              obtain ⟨π', hpe'⟩ := hpe.rebase pre'
              exact ⟨out, π', hpe', .refl⟩
          | succ i ihIndex =>
              intro π π_out out hpe pre'
              have hi' : i ≤ n :=
                Nat.le_trans (Nat.le_succ i) hi
              have hlt : i < n :=
                Nat.lt_of_succ_le hi
              obtain ⟨mid, π_mid, hmid, hsteps⟩ :=
                ihIndex hi' (by omega) hpe pre'
              obtain ⟨out', π', hout, hsteps'⟩ :=
                (@ih i (by simpa [n] using hlt)).eval
                  hmid hcap pre'
              exact ⟨out', π', hout,
                .trans hsteps hsteps'⟩
        obtain ⟨out', π', htargetPe, hsteps⟩ :=
          htransport n (Nat.le_refl _) (by omega) hinnerPe0 pre'
        exact ⟨out', π', htargetPe, hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.fakeMutLoanDeadLeft rfl hdead hinner)⟩
    | enterFakeMutLoan hv hinnerPe =>
        injection hv with hα hinner
        subst_vars
        exact ih.eval hinnerPe hcap pre'
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.shrLoan rfl rfl hle hguard hinner)⟩
    | enterSharedLoan hv hk hinnerPe =>
        injection hv with hℓ hα hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [PathElem.loan])
        exact ⟨out', π',
          .enterSharedLoan rfl hk hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.shrLoanDeadLeft rfl hdead hinner)⟩
    | enterSharedLoan hv hk hinnerPe =>
        injection hv with hℓ hα hinner
        subst_vars
        exact ih.eval hinnerPe hcap pre'
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.box rfl rfl hinner)⟩
    | derefBox hv hP hinnerPe =>
        injection hv with hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [PathElem.deref])
        exact ⟨out', π', .derefBox rfl rfl hpe', hsteps⟩
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.tuple rfl rfl hlen hcomponents)⟩
    | @fieldTuple _ _ _ component _ vs index
        _ _ _ hv hlookup hP hinnerPe =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [PathElem.field _])
        exact ⟨out', π',
          .fieldTuple rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.adt rfl rfl hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents
            hfields)⟩
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv hlookupF hP hinnerPe =>
        injection hv with hT hn hc hα hτ hvs
        subst_vars
        rename_i index _
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookupF
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [PathElem.field _])
        exact ⟨out', π',
          .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | fieldVariants hv _ _ _ => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ
      hsource htarget hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.variants rfl rfl hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀ hnone hincl₀ hlenμ₀ hμ₀ hσ₀
              hlnew₀ hcnew₀ hlen hcomponents)⟩
    | fieldTuple hv _ _ _ => simp at hv
    | @fieldVariants π₁ π₁' v₁ υ_f v₁' T₁ n₁ τs₁ υs₁ V₁ index P₁ Q₁ k₁ hv hlookupF hP hinnerPe =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookupF
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [PathElem.field _])
        exact ⟨out', π',
          .fieldVariants rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | fieldAdt hv _ _ _ => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hnone hlen hcomponents ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.consVariants rfl rfl hd hn hlenV hnone hlen hcomponents)⟩
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv hlookupF hP hinnerPe =>
        injection hv with hT hn hc hα hτ hvs
        subst_vars
        rename_i index _
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookupF
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [PathElem.field _])
        exact ⟨out', π',
          .fieldVariants rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | fieldVariants hv _ _ _ => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hlen hcomponents ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.variantsCons rfl rfl hd hn hlenV hlen hcomponents)⟩
    | fieldTuple hv _ _ _ => simp at hv
    | @fieldVariants π₁ π₁' v₁ υ_f v₁' T₁ n₁ τs₁ υs₁ V₁ index P₁ Q₁ k₁ hv hlookupF hP hinnerPe =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookupF
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [PathElem.field _])
        exact ⟨out', π',
          .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | fieldAdt hv _ _ _ => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V
      hsource htarget hlenτ hcompτ hlen hcomponents hd hlenα hn hex hσ htyped ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.variantsAdt rfl rfl hlenτ hcompτ hlen hcomponents hd hlenα hn hex hσ htyped)⟩
    | fieldTuple hv _ _ _ => simp at hv
    | @fieldVariants π₁ π₁' v₁ υ_f v₁' T₁ n₁ τs₁ υs₁ V₁ index P₁ Q₁ k₁ hv hlookupF hP hinnerPe =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookupF
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [PathElem.field _])
        exact ⟨out', π',
          .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | fieldAdt hv _ _ _ => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [PathElem.bot])
    exact ⟨out', π',
      .enterVirtualBottom rfl hpe', hsteps⟩
  case mutBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [PathElem.bot])
    exact ⟨out', π',
      .enterDeadMutBorrow rfl hpe', hsteps⟩
  case shrBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [PathElem.bot])
    exact ⟨out', π',
      .enterDeadShrBorrow rfl hpe', hsteps⟩
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.botBotEmpty (Α := Α) (Λ := Λ)
            rfl rfl hcompat)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.botBotValue rfl rfl hcompat
            hinner hforget htype)⟩
    | enterVirtualBottom hv hinnerPe =>
        injection hv with hopt hτ
        injection hopt with hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [PathElem.bot])
        exact ⟨out', π',
          .enterVirtualBottom rfl hpe', hsteps⟩
    | enterDeadMutBorrow hv hinnerPe => simp at hv
    | enterDeadShrBorrow hv hinnerPe => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.deadMutBorrowValue rfl rfl hα hp hc
            hinner hforget htype)⟩
    | enterVirtualBottom hv hinnerPe => simp at hv
    | enterDeadMutBorrow hv hinnerPe =>
        cases hv
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [PathElem.bot])
        exact ⟨out', π',
          .enterDeadMutBorrow rfl hpe', hsteps⟩
    | enterDeadShrBorrow hv hinnerPe => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.deadShrBorrowValue rfl rfl hα hs
            hinner hforget htype)⟩
    | enterVirtualBottom hv hinnerPe => simp at hv
    | enterDeadMutBorrow hv hinnerPe => simp at hv
    | enterDeadShrBorrow hv hinnerPe =>
        cases hv
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [PathElem.bot])
        exact ⟨out', π',
          .enterDeadShrBorrow rfl hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [PathElem.loan])
    exact ⟨out', π',
      .enterVirtualMutLoan rfl hcap hpe', hsteps⟩
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [PathElem.loan])
    exact ⟨out', π',
      .enterFakeMutLoan rfl hpe', hsteps⟩
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [PathElem.loan])
    have hne : capa ≠ .mut := by
      intro heq
      rcases hcap with heq' | ⟨β, heq'⟩
      · rw [heq] at heq'
        cases heq'
      · rw [heq] at heq'
        cases heq'
    exact ⟨out', π',
      .enterSharedLoan rfl hne hpe', hsteps⟩
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    /- `Subtype-PinnedMutableBorrow` keeps the content, so an evaluation that
       enters it is replayed verbatim. -/
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.pinnedMutBorrow (Α := Α) (Λ := Λ) rfl rfl hβ hp hc)⟩
    | derefPinnedMutBorrow hv hP hallow hinner =>
        injection hv with hℓ hα₀ hβ hτ₀ hτp hτc hvc
        subst_vars
        obtain ⟨π', hpe'⟩ := hinner.rebase (pre' ++ [PathElem.deref])
        exact ⟨out, π', .derefPinnedMutBorrow rfl rfl hallow hpe', .refl⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
    | enterVirtualBottom hv _ | enterDeadShrBorrow hv _ | enterDeadMutBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    /- There is no place-evaluation rule that *enters* a cyclic mutable
       borrow, so the evaluation stops at the root. -/
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.cyclicMutBorrow (Α := Α) (Λ := Λ) rfl rfl hle hp hc)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | ifThenElse hv _ | cyclicMutLoan hv _ _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.cyclicMutLoan (Λ := Λ)
            rfl rfl hle hprefix hseq hdead)⟩
    | cyclicMutLoan hv hread_b hinner =>
        /- The jump depends only on the loan identifier, which retargeting
           preserves, so the target performs the very same jump. -/
        injection hv with hvis hℓ hα hτf hτs
        subst_vars
        exact ⟨out, π_out,
          .cyclicMutLoan rfl hread_b hinner, .refl⟩
    | ifThenElse hv _ => cases hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefPinnedMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | enterDeadMutBorrow hv _ => simp at hv
    | enterDeadShrBorrow hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv

theorem Subtype.placeEval_sameEnv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v')
    {π π_out : Path} {P : Projs}
    {capa : Capa} {out : Value}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval Γ Ω pre' v' P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' :=
  hsub.placeEvalTargets_sameEnv.eval hpe hcap pre'

theorem SubtypeSteps.placeEval_sameEnv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {v v' : Value} (hsteps : SubtypeSteps D Δ Γ v v')
    {π π_out : Path} {P : Projs}
    {capa : Capa} {out : Value}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval Γ Ω pre' v' P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' := by
  induction hsteps generalizing π π_out P capa out pre' with
  | refl =>
      obtain ⟨π', hpe'⟩ := hpe.rebase pre'
      exact ⟨out, π', hpe', .refl⟩
  | step hsub =>
      exact hsub.placeEval_sameEnv hpe hcap pre'
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      obtain ⟨out₁, π₁, hpe₁, hsteps₀₁⟩ :=
        ih₀₁ hpe hcap pre'
      obtain ⟨out₂, π₂, hpe₂, hsteps₁₂⟩ :=
        ih₁₂ hpe₁ hcap pre'
      exact ⟨out₂, π₂, hpe₂,
        .trans hsteps₀₁ hsteps₁₂⟩

private theorem SubtypeSteps.mutLoanOrigin_true (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value}
    (hsteps : SubtypeSteps D Δ Γ v v')
    (hwfv : ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true) (hHL : v.HiddenLive Γ)
    {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (hread : Read v' Q (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (Q₀ : PathElems) (vis₀ : Bool) (β₀ β : Lifetime)
      (σ_f : BC.Ty) (σs : List BC.Ty),
      Read v Q₀ (.mutLoan vis₀ ℓ β₀ β σ_f σs) := by
  induction hsteps generalizing Q vis α₀ α τ_f τs with
  | refl =>
      exact ⟨Q, vis, α₀, α, τ_f, τs, hread⟩
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwfv
      obtain ⟨Q₀, vis₀, β, σs, hsource, hbranches,
          hle, hfuture⟩ :=
        Subtype.mutLoanOrigin hD
          (hwf.mono_alpha Finset.subset_union_left)
          (hsub.mono_alpha (Α' := Α₀ ∪ Α₁) Finset.subset_union_right) hHL
          hread
      exact ⟨Q₀, vis₀, α₀, β, τ_f, σs, hsource⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      obtain ⟨Q₁, vis₁, β₀, β, σ_f, σs, hread₁⟩ :=
        ih₁₂ (h₀₁.wellFormed_true hD hwfv hHL) (fun η hη => hHL η (h₀₁.hidden_subset η hη)) hread
      exact ih₀₁ hwfv hHL hread₁

theorem SubtypeSteps.mutLoanOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {allowDead : Bool} {v v' : Value}
    (hsteps : SubtypeSteps D Δ Γ v v')
    (hwfv : ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α allowDead) (hHL : v.HiddenLive Γ)
    {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (hread : Read v' Q (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (Q₀ : PathElems) (vis₀ : Bool) (β₀ β : Lifetime)
      (σ_f : BC.Ty) (σs : List BC.Ty),
      Read v Q₀ (.mutLoan vis₀ ℓ β₀ β σ_f σs) :=
  hsteps.mutLoanOrigin_true hD
    (hwfv.imp fun _ hw => hw.to_allowDead) hHL hread

theorem SubtypeSteps.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value}
    (hsteps : SubtypeSteps D Δ Γ v v')
    {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : Read v' Q
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (Q₀ : PathElems) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Ty) (w_c : Value),
      Read v Q₀ (.mutBorrow ℓ β₀ β τ_p_0 σ_p w_c) := by
  induction hsteps generalizing Q α₀ α τ_p v_c with
  | refl =>
      exact ⟨Q, α₀, α, τ_p, v_c, hread⟩
  | step hsub =>
      obtain ⟨Q₀, β₀, β, σ_p, w_c,
          hsource, htrace⟩ :=
        hsub.mutBorrowOrigin hread
      exact ⟨Q₀, β₀, β, σ_p, w_c, hsource⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      obtain ⟨Q₁, β₀, β, σ_p, w_c, hread₁⟩ :=
        ih₁₂ hread
      exact ih₀₁ hread₁

private theorem Value.SharedLoanUnique.loanChild {source child : Value}
    (h : source.SharedLoanUnique) (hc : source.childAt .loan = some child) :
    child.SharedLoanUnique := by
  intro Q Q' vis vis' ℓ α α' v v' hr hr'
  exact (List.cons.inj (h (Read.cons_iff.mpr ⟨child, hc, hr⟩)
    (Read.cons_iff.mpr ⟨child, hc, hr'⟩))).2

private theorem Value.SharedLoanUnique.of_loanChild {target child : Value}
    (h : child.SharedLoanUnique)
    (hn : ∀ vis ℓ α v, target ≠ .shrLoan vis ℓ α v)
    (hc : ∀ e c, target.childAt e = some c → e = .loan ∧ c = child) :
    target.SharedLoanUnique := by
  have read_child : ∀ {Q vis ℓ α v}, Read target Q (.shrLoan vis ℓ α v) →
      ∃ R, Q = .loan :: R ∧ Read child R (.shrLoan vis ℓ α v) := by
    intro Q vis ℓ α v hr
    cases Q with
    | nil => exact (hn _ _ _ _ (hr.det (.base rfl rfl)).symm).elim
    | cons e Q =>
        obtain ⟨c, he, hinner⟩ := Read.cons_iff.mp hr
        obtain ⟨rfl, rfl⟩ := hc e c he
        exact ⟨Q, rfl, hinner⟩
  intro Q Q' vis vis' ℓ α α' v v' hr hr'
  obtain ⟨R, rfl, hr₀⟩ := read_child hr
  obtain ⟨R', rfl, hr₁⟩ := read_child hr'
  exact congrArg (List.cons PathElem.loan) (h hr₀ hr₁)

private theorem Value.SharedLoanUnique.of_botChild {target child : Value}
    (h : child.SharedLoanUnique)
    (hn : ∀ vis ℓ α v, target ≠ .shrLoan vis ℓ α v)
    (hc : ∀ e c, target.childAt e = some c → e = .bot ∧ c = child) :
    target.SharedLoanUnique := by
  have read_child : ∀ {Q vis ℓ α v}, Read target Q (.shrLoan vis ℓ α v) →
      ∃ R, Q = .bot :: R ∧ Read child R (.shrLoan vis ℓ α v) := by
    intro Q vis ℓ α v hr
    cases Q with
    | nil => exact (hn _ _ _ _ (hr.det (.base rfl rfl)).symm).elim
    | cons e Q =>
        obtain ⟨c, he, hinner⟩ := Read.cons_iff.mp hr
        obtain ⟨rfl, rfl⟩ := hc e c he
        exact ⟨Q, rfl, hinner⟩
  intro Q Q' vis vis' ℓ α α' v v' hr hr'
  obtain ⟨R, rfl, hr₀⟩ := read_child hr
  obtain ⟨R', rfl, hr₁⟩ := read_child hr'
  exact congrArg (List.cons PathElem.bot) (h hr₀ hr₁)

private theorem Value.SharedLoanUnique.physicalChild {source child : Value} {e : PathElem}
    (h : source.SharedLoanUnique) (hc : source.childAt e = some child) :
    child.SharedLoanUnique := by
  intro Q Q' vis vis' ℓ α α' v v' hr hr'
  have he := h (Read.cons_iff.mpr ⟨child, hc, hr⟩) (Read.cons_iff.mpr ⟨child, hc, hr'⟩)
  exact (List.cons.inj he).2

private theorem Value.SharedLoanUnique.ifThenElse {s : SymbolicId} {b : Bool}
    {v : Value} {τ_i_0 τ : BC.Ty} (h : v.SharedLoanUnique) :
    (Value.ifThenElse s b v τ_i_0 τ).SharedLoanUnique := by
  intro Q Q' vis vis' ℓ α α' c c' hr hr'
  obtain ⟨P, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
  obtain ⟨P', rfl, hi'⟩ := hr'.ifThenElse_payload (by intro he; cases he)
  exact congrArg (List.cons PathElem.ifThenElse) (h hi hi')

theorem Subtype.sharedLoanUnique_of_retarget {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v')
    (huniq : v.SharedLoanUnique) :
    v'.SharedLoanUnique := by
  revert huniq
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ =>
      source.SharedLoanUnique → target.SharedLoanUnique)
  case fnPtr =>
    intro Α Λ source target f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hs ht hshape hsub hu
    subst ht
    intro Q Q' vis vis' ℓ α α' c c' hr hr'
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case literalValue =>
    intro Α Λ source target lit hs ht hu
    subst ht
    intro Q Q' vis vis' ℓ α α' c c' hr hr'
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case symbolicElim =>
    intro Α Λ source target s lv hs ht hu
    subst ht
    intro Q Q' vis vis' ℓ α α' c c' hr hr'
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case symbolicSubtype =>
    intro Α Λ source target s vis lv lv' hs ht hi ih hu
    subst ht
    intro Q Q' vis vis' ℓ α α' c c' hr hr'
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hs ht hi hb ih hu
    subst hs; subst ht
    exact Value.SharedLoanUnique.ifThenElse (ih (hu.physicalChild (e := .ifThenElse) rfl))
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih hu
    subst hs; subst ht
    apply Value.SharedLoanUnique.of_loanChild (child := c') (ih (hu.loanChild rfl))
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case resBorrow =>
    intro Α Λ source target res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hs ht ha hb hp hseq hf hres
        hu
    subst ht
    intro Q Q' vis vis' ℓ' γ γ' c c' hr hr'
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c β₀ β β' f₀ f f' p ts ts' hs ht hb hp hf hseq hu
    subst ht
    intro Q Q' vis vis' ℓ' γ γ' c c' hr hr'
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  case cyclicResLoan =>
    intro Α Λ source target c vis vis' ℓ Α_c β₀ β β' f ts ts' hs ht hb hp hseq hd hu
    subst hs; subst ht
    apply Value.SharedLoanUnique.of_loanChild (child := c) (hu.loanChild rfl)
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoan =>
    intro Α Λ source target l l' α α' β β' p p' c c' f f' hs ht hb hd hl hty ih hu
    subst hs; subst ht
    apply Value.SharedLoanUnique.of_loanChild (child := l') (ih (hu.loanChild rfl))
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrow =>
    intro Α Λ source target b b' α α' β β' p p' f f' hs ht hb hl hty ih hu
    subst hs; subst ht
    apply Value.SharedLoanUnique.of_loanChild (child := b') (ih (hu.loanChild rfl))
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoanLeft =>
    intro Α Λ source target l α β p c f hs hf hd hl he ih hu
    subst hs
    exact ih (hu.loanChild rfl)
  case activatedResBorrowLeft =>
    intro Α Λ source target b α β p f hs hd hl he ih hu
    subst hs
    exact ih (hu.loanChild rfl)
  case activatedResLoanRight =>
    intro Α Λ source target α β p c f ht hd hpc hcf hs hu
    subst ht
    apply hu.of_loanChild
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrowRight =>
    intro Α Λ source target α β p f ht hs hu
    subst ht
    apply hu.of_loanChild
    · intros; simp
    · intro e d he
      cases e with
      | loan => exact ⟨rfl, Option.some.inj he.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => cases he
  case refl =>
    intro Α Λ source target heq
    subst target
    exact fun h => h
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact fun h => ih₁₂ (ih₀₁ h)
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' k γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | derefMutBorrow hvalue hQ hinner =>
        injection hvalue with hℓ hα₀ hα hτ hcurTarget
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | derefMutBorrow hvalue' hQ' hinner' =>
            injection hvalue' with hℓ' hα₀' hα' hτ' hcurTarget'
            subst_vars
            have huniqInner : v_c.SharedLoanUnique := by
              intro R R' visR visR' j δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.derefMutBorrow rfl rfl h₀)
                (Read.derefMutBorrow rfl rfl h₁))).2
            have heq := ih huniqInner hinner hinner'
            exact congrArg (fun R => PathElem.deref :: R) heq
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    exact huniq (Read.of_sameChildren (fun e => Value.childAt_deadMutBorrow_eq' e) hread (by simp))
      (Read.of_sameChildren (fun e => Value.childAt_deadMutBorrow_eq' e) hread' (by simp))
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared huniq
    subst source
    subst target
    intro Q Q' visQ visQ' k γ γ' u u' hread
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    exact huniq (Read.of_sameChildren (fun e => Value.childAt_deadShrBorrow_eq' e) hread (by simp))
      (Read.of_sameChildren (fun e => Value.childAt_deadShrBorrow_eq' e) hread' (by simp))
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead huniq
    subst source
    subst target
    intro Q Q' visQ visQ' k γ γ' u u' hread
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | virtualMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα₀ hα htargetInner hτf hτs
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | virtualMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα₀' hα' htargetInner' hτf' hτs'
            subst_vars
            have huniqInner : inner.SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.virtualMutLoan rfl rfl h₀)
                (Read.virtualMutLoan rfl rfl h₁))).2
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | fakeMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα htargetInner
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fakeMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα' htargetInner'
            subst_vars
            have huniqInner : inner.SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fakeMutLoan rfl rfl h₀)
                (Read.fakeMutLoan rfl rfl h₁))).2
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih huniq
    subst source
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' visR visR' k δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.virtualMutLoan rfl rfl h₀)
        (Read.virtualMutLoan rfl rfl h₁))).2
    have hprefixUnique : ∀ i, i ≤ (τ_f :: τs).length →
        (hiVl : i < vl.length) → vl[i].SharedLoanUnique := by
      intro i hi hiVl
      induction i with
      | zero =>
          rw [hfirst]
          exact huniqInner
      | succ i ihIndex =>
          have hi' : i ≤ (τ_f :: τs).length :=
            Nat.le_trans (Nat.le_succ i) hi
          have hlt : i < (τ_f :: τs).length :=
            Nat.lt_of_succ_le hi
          intro Q Q' visQ visQ' ℓ β β' u u' hread hread'
          exact ih i hlt (ihIndex hi' (by omega))
            hread hread'
    have htargetUnique :
        vl[(τ_f :: τs).length].SharedLoanUnique :=
      hprefixUnique (τ_f :: τs).length (Nat.le_refl _) (by omega)
    rw [hlast] at htargetUnique
    intro Q Q' visQ visQ' ℓ β β' u u' hread hread'
    exact htargetUnique hread hread'
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih huniq
    subst source
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' visR visR' k δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.fakeMutLoan rfl rfl h₀)
        (Read.fakeMutLoan rfl rfl h₁))).2
    intro Q Q' visQ visQ' ℓ β β' u u' hread hread'
    exact (ih huniqInner) hread hread'
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' k α β
      hsource htarget hle hguard hinner ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' visR visR' j δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.shrLoan rfl rfl h₀)
        (Read.shrLoan rfl rfl h₁))).2
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | base hpath hvalue =>
        subst hpath
        injection hvalue with hℓ hγ hu
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            rfl
        | shrLoan hwrap hpath' hinnerRead' =>
            injection hwrap with hk hβ htargetInner
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead' with
              ⟨R, visSrc, δ, w, hsourceRead, hbranches⟩ | hfresh
            · have heq := huniq
                (Read.base rfl rfl)
                (Read.shrLoan rfl rfl hsourceRead)
              simp at heq
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | shrLoan hwrap hpath hinnerRead =>
        injection hwrap with hk hβ htargetInner
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            injection hvalue' with hℓ hγ hu
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead with
              ⟨R, visSrc, δ, w, hsourceRead, hbranches⟩ | hfresh
            · have heq := huniq
                (Read.shrLoan rfl rfl hsourceRead)
                (Read.base rfl rfl)
              simp at heq
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | shrLoan hwrap' hpath' hinnerRead' =>
            injection hwrap' with hk' hβ' htargetInner'
            subst_vars
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.loan :: R) heq
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis k α
      hsource hdead hinner ih huniq
    subst source
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' visR visR' j δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.shrLoan rfl rfl h₀)
        (Read.shrLoan rfl rfl h₁))).2
    intro Q Q' visQ visQ' ℓ β β' u u' hread hread'
    exact (ih huniqInner) hread hread'
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | derefBox hvalue hpath hinnerRead =>
        injection hvalue with htargetInner
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | derefBox hvalue' hpath' hinnerRead' =>
            injection hvalue' with htargetInner'
            subst_vars
            have huniqInner : inner.SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.derefBox rfl rfl h₀)
                (Read.derefBox rfl rfl h₁))).2
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.deref :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | @fieldTuple _ _ componentI valuesI indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fieldAdt hvalue' _ _ _ => simp at hvalue'
        | fieldVariants hvalue' _ _ _ => simp at hvalue'
        | @fieldTuple _ _ componentJ valuesJ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldAdt hv _ _ _ => simp at hv
    | fieldVariants hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case adt =>
    intro Α Λ source target T n cons cons' βs βs' τs' τs'' vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hbcsub hη hφ hζ hex hlen hcomponents hfieldTypes ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | @fieldAdt _ _ componentI TI nI? consI αsI τsI valuesI _ _ _ indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fieldTuple hvalue' _ _ _ => simp at hvalue'
        | fieldVariants hvalue' _ _ _ => simp at hvalue'
        | @fieldAdt _ _ componentJ TJ nJ? consJ αsJ τsJ valuesJ _ _ _ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | fieldTuple hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ
      hsource htarget hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | @fieldVariants _ _ componentI TI nI? τsI valuesI VI indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fieldTuple hvalue' _ _ _ => simp at hvalue'
        | fieldAdt hvalue' _ _ _ => simp at hvalue'
        | @fieldVariants _ _ componentJ TJ nJ? τsJ valuesJ VJ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldTuple hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hnone hlen hcomponents ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | @fieldVariants _ _ componentI TI nI? τsI valuesI VI indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fieldTuple hvalue' _ _ _ => simp at hvalue'
        | fieldAdt hvalue' _ _ _ => simp at hvalue'
        | @fieldVariants _ _ componentJ TJ nJ? τsJ valuesJ VJ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldTuple hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V
      hsource htarget hd hn hlenV hlen hcomponents ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | @fieldAdt _ _ componentI TI nI? consI αsI τsI valuesI _ _ _ indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fieldTuple hvalue' _ _ _ => simp at hvalue'
        | fieldVariants hvalue' _ _ _ => simp at hvalue'
        | @fieldAdt _ _ componentJ TJ nJ? consJ αsJ τsJ valuesJ _ _ _ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | fieldTuple hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V
      hsource htarget hlenτ hcompτ hlen hcomponents hd hlenα hn hex hσ htyped ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | @fieldAdt _ _ componentI TI nI? consI αsI τsI valuesI _ _ _ indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fieldTuple hvalue' _ _ _ => simp at hvalue'
        | fieldVariants hvalue' _ _ _ => simp at hvalue'
        | @fieldAdt _ _ componentJ TJ nJ? consJ αsJ τsJ valuesJ _ _ _ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' visR visR' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, visSrc₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, visSrc₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldVariants rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | fieldTuple hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | bot hvalue hpath hinnerRead =>
        injection hvalue with hoption hτ
        injection hoption with htargetInner
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | bot hvalue' hpath' hinnerRead' =>
            injection hvalue' with hoption' hτ'
            injection hoption' with htargetInner'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.bot :: R) heq
        | deadMutBorrow hvalue' hpath' hinnerRead' => simp at hvalue'
        | deadShrBorrow hvalue' hpath' hinnerRead' => simp at hvalue'
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue hpath hinnerRead => simp at hvalue
    | deadShrBorrow hvalue hpath hinnerRead => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih huniq
    subst source
    subst target
    have huniqInner : inner.SharedLoanUnique :=
      Value.SharedLoanUnique.physicalChild (e := .bot) huniq rfl
    show Value.SharedLoanUnique (Value.deadMutBorrow aT tp0 tp' tc0 tc' (some inner'))
    exact Value.SharedLoanUnique.of_botChild (ih huniqInner) (fun _ _ _ _ h => by cases h)
      (fun e c he => by
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at he
            exact ⟨rfl, he.symm⟩
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih huniq
    subst source
    subst target
    have huniqInner : inner.SharedLoanUnique :=
      Value.SharedLoanUnique.physicalChild (e := .bot) huniq rfl
    show Value.SharedLoanUnique (Value.deadShrBorrow aT t0 t' (some inner'))
    exact Value.SharedLoanUnique.of_botChild (ih huniqInner) (fun _ _ _ _ h => by cases h)
      (fun e c he => by
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at he
            exact ⟨rfl, he.symm⟩
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
  case mutBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih huniq
    subst target
    exact Value.SharedLoanUnique.of_botChild (ih huniq) (fun _ _ _ _ h => by cases h)
      (fun e c he => by
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at he
            exact ⟨rfl, he.symm⟩
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
  case shrBorrowDeadRight =>
    intro Α Λ inner target inner' α' τ'
      htarget hdead hinner hforget hcompat ih huniq
    subst target
    exact Value.SharedLoanUnique.of_botChild (ih huniq) (fun _ _ _ _ h => by cases h)
      (fun e c he => by
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at he
            exact ⟨rfl, he.symm⟩
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih huniq
    subst source
    subst target
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' visR visR' k δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.bot rfl rfl h₀)
        (Read.bot rfl rfl h₁))).2
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | bot hvalue hpath hinnerRead =>
        injection hvalue with hoption hτ
        injection hoption with htargetInner
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | bot hvalue' hpath' hinnerRead' =>
            injection hvalue' with hoption' hτ'
            injection hoption' with htargetInner'
            subst_vars
            have heq := (ih huniqInner) hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.bot :: R) heq
        | deadMutBorrow hvalue' hpath' hinnerRead' => simp at hvalue'
        | deadShrBorrow hvalue' hpath' hinnerRead' => simp at hvalue'
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue hpath hinnerRead => simp at hvalue
    | deadShrBorrow hvalue hpath hinnerRead => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
      huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | virtualMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα₀ hα htargetInner hτf hτs
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | virtualMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα₀' hα' htargetInner' hτf' hτs'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | fakeMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα htargetInner
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | fakeMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα' htargetInner'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis k α
      hsource htarget hfreshRoot hfreshSource hguard hinner ih huniq
    subst source
    subst target
    intro Q Q' visQ visQ' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | base hpath hvalue =>
        subst hpath
        injection hvalue with hℓ hγ hu
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            rfl
        | shrLoan hwrap hpath' hinnerRead' =>
            injection hwrap with hk hα htargetInner
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead' with
              ⟨R, visSrc, δ, w, hsourceRead, hbranches⟩ | hfresh
            · exact (hfreshSource
                hsourceRead.sharedLoan_mem_loanSet).elim
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | shrLoan hwrap hpath hinnerRead =>
        injection hwrap with hk hα htargetInner
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            injection hvalue' with hℓ hγ hu
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead with
              ⟨R, visSrc, δ, w, hsourceRead, hbranches⟩ | hfresh
            · exact (hfreshSource
                hsourceRead.sharedLoan_mem_loanSet).elim
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | shrLoan hwrap' hpath' hinnerRead' =>
            injection hwrap' with hk' hα' htargetInner'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => PathElem.loan :: R) heq
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc huniq
    subst source
    subst target
    intro Q Q' visQ visQ' k γ γ' u u' hread hread'
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       inner uniqueness comes from the source itself, not from an induction
       hypothesis. It is established before the inversions below so that the
       substitutions they perform rewrite it along with everything else. -/
    have huniqInner : v_c.SharedLoanUnique := by
      intro R R' visR visR' j δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.cyclicMutBorrow rfl rfl h₀)
        (Read.cyclicMutBorrow rfl rfl h₁))).2
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | cyclicMutBorrow hvalue hQ hinner =>
        injection hvalue with hℓ hβ hτp hτc hcurTarget
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | cyclicMutBorrow hvalue' hQ' hinner' =>
            injection hvalue' with hℓ' hβ' hτp' hτc' hcurTarget'
            subst_vars
            have heq := huniqInner hinner hinner'
            exact congrArg (fun R => PathElem.cycle :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | pinnedMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc huniq
    subst source
    subst target
    intro Q Q' visQ visQ' k γ γ' u u' hread hread'
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       inner uniqueness comes from the source itself, not from an induction
       hypothesis. It is established before the inversions below so that the
       substitutions they perform rewrite it along with everything else. -/
    have huniqInner : v_c.SharedLoanUnique := by
      intro R R' visR visR' j δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.pinnedMutBorrow rfl rfl h₀)
        (Read.pinnedMutBorrow rfl rfl h₁))).2
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | pinnedMutBorrow hvalue hQ hinner =>
        injection hvalue with hℓ hα₀ hβ hτ₀ hτp hτc hcurTarget
        subst_vars
        cases hread' with
        | var hvalue | resLoan hvalue | activatedResLoan hvalue
        | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
        | pinnedMutBorrow hvalue' hQ' hinner' =>
            injection hvalue' with hℓ' hα₀' hβ' hτ₀' hτp' hτc' hcurTarget'
            subst_vars
            have heq := huniqInner hinner hinner'
            exact congrArg (fun R => PathElem.deref :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ | deadShrBorrow hvalue _ _ | deadMutBorrow hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | fieldVariants hvalue _ _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead huniq
    subst source
    subst target
    intro Q Q' visQ visQ' k γ γ' u u' hread hread'
    cases hread with
    | var hvalue | resLoan hvalue | activatedResLoan hvalue
    | activatedResBorrow hvalue | cyclicResLoan hvalue | ifThenElse hvalue => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | pinnedMutBorrow hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | fieldVariants hvalue _ _ _ => simp at hvalue

end BorrowCheck.LLBCA

end
