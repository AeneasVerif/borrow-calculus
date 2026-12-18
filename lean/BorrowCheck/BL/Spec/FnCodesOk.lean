module

public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BC.Proofs.FullLifetimes

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The codes of an interpretation agree with its shares: every coded variable has a well-formed closed reading whose
    skeleton and slot atoms (up to future deaths) are its code, and whose translation is the variable's share. -/

namespace BorrowCheck.BC

section ResolveIte
variable (sym : SymbolicId → Literal.Ty → Literal.Val)

theorem Ty.resolve_resolveIte : ∀ τ : Ty, (τ.resolveIte sym).resolve sym = τ.resolve sym := by
  apply Ty.induct
  case lit => intros; simp [Ty.resolveIte, Ty.resolve, Ty.symbolicIds]
  case var => intros; simp [Ty.resolveIte, Ty.resolve, Ty.symbolicIds]
  case symbolic => intros; simp [Ty.resolveIte, Ty.resolve, Ty.symbolicIds]
  case mutBorrow => intro _ _ _ ih₁ ih₂; simp [Ty.resolveIte, Ty.resolve, ih₁, ih₂]
  case mutLoan => intro _ _ ih; simp [Ty.resolveIte, Ty.resolve, ih]
  case shrBorrow => intro _ _ ih; simp [Ty.resolveIte, Ty.resolve, ih]
  case shrLoan => intro _ _ ih; simp [Ty.resolveIte, Ty.resolve, ih]
  case box => intro _ ih; simp [Ty.resolveIte, Ty.resolve, ih]
  case bot => intros; simp [Ty.resolveIte, Ty.resolve, Ty.symbolicIds]
  case resBorrow => intro _ _ _ _ ih₁ ih₂; simp [Ty.resolveIte, Ty.resolve, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃; simp [Ty.resolveIte, Ty.resolve, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp only [Ty.resolveIte, Ty.resolve]; split <;> simp [ih₁, ih₂]
  case tuple => intro τs ih; simp only [Ty.resolveIte, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih
  case adt => intro _ _ τs ih; simp only [Ty.resolveIte, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih
  case cons => intro _ _ τs υs _ ih₂; simp only [Ty.resolveIte, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.resolveIte, Ty.resolve, List.map_map, ih]; congr 1; exact List.map_congr_left ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.resolveIte_variants, Ty.resolve_variants, Ty.resolve_variants, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)

theorem Ty.Formed.shape_resolveIte {D : DeclCtx} {τ : Ty} (h : τ.Formed D) : (τ.resolveIte sym).shape = τ.shape := by
  induction h with
  | lit | var | symbolic => simp [Ty.resolveIte, Ty.shape]
  | ifThenElse s _ _ hsh ih₀ ih₁ => simp only [Ty.resolveIte, Ty.shape]; split <;> simp [ih₀, ih₁, hsh]
  | bot => simp [Ty.resolveIte, Ty.shape]
  | tuple _ ih => simp only [Ty.resolveIte, Ty.shape, List.map_map]; congr 1; exact List.map_congr_left ih
  | adt _ _ ih => simp only [Ty.resolveIte, Ty.shape, List.map_map]; congr 1; exact List.map_congr_left ih
  | cons => simp [Ty.resolveIte, Ty.shape]
  | box _ ih | mutLoan _ _ ih | shrLoan _ _ ih | shrBorrow _ _ ih => simp [Ty.resolveIte, Ty.shape, ih]
  | mutBorrow _ _ _ ih₁ ih₂ | resBorrow _ _ _ _ ih₁ ih₂ => simp [Ty.resolveIte, Ty.shape, ih₁, ih₂]
  | resLoan _ _ _ _ _ _ _ ih₂ _ => simp [Ty.resolveIte, Ty.shape, ih₂]
  | fnPtr _ _ ihs ih =>
    simp only [Ty.resolveIte, Ty.shape, List.map_map, ih]; congr 1; exact List.map_congr_left ihs
  | variants => simp [Ty.resolveIte, Ty.shape]

end ResolveIte

/-- **Resolving the conditionals keeps well-formedness.** -/
theorem Ty.WellFormed.resolveIte (sym : SymbolicId → Literal.Ty → Literal.Val) {D : DeclCtx} {Δ : TyVarCtx}
    {τ : Ty} (h : τ.WellFormed D Δ) : (τ.resolveIte sym).WellFormed D Δ := by
  have cmp : ∀ {τ : Ty}, τ.WellFormed D Δ → (τ.resolveIte sym).WellFormed D Δ → Compat D τ (τ.resolveIte sym) :=
    fun hw hw' => Compat.ofShape hw hw' (hw.formed.shape_resolveIte sym).symm
  induction h using Ty.WellFormed.rec with
  | lit hv => subst hv; simp only [Ty.resolveIte]; exact .lit rfl
  | var hv hm => subst hv; simp only [Ty.resolveIte]; exact .var rfl hm
  | symbolic hv => subst hv; simp only [Ty.resolveIte]; exact .symbolic rfl
  | tuple hv _ ih =>
    subst hv; simp only [Ty.resolveIte]
    exact .tuple rfl fun i hi => by
      simp only [List.getElem_map]; exact ih i (by simpa using hi)
  | adt hv hd hlα hlτ _ ih =>
    subst hv; simp only [Ty.resolveIte]
    exact .adt rfl hd hlα (by simp [hlτ]) fun j hj => by
      simp only [List.getElem_map]; exact ih j (by simpa using hj)
  | @cons v T n τs υs T_d σ hv hτ hd hlτ hn hlen hσ hcp hυ _ ihυ =>
    subst hv; simp only [Ty.resolveIte]
    refine .cons rfl hτ hd hlτ hn (by simp [hlen]) hσ (fun k hk => ?_) fun k hk => ?_
    · have hk' : k < υs.length := by simpa using hk
      simp only [List.getElem_map]
      exact (hcp k hk').trans (cmp (hυ k hk') (ihυ k hk'))
    · simp only [List.getElem_map]; exact ihυ k (by simpa using hk)
  | box hv _ ih => subst hv; simp only [Ty.resolveIte]; exact .box rfl ih
  | shrBorrow hv _ ih => subst hv; simp only [Ty.resolveIte]; exact .shrBorrow rfl ih
  | mutLoan hv _ ih => subst hv; simp only [Ty.resolveIte]; exact .mutLoan rfl ih
  | shrLoan hv _ ih => subst hv; simp only [Ty.resolveIte]; exact .shrLoan rfl ih
  | bot hv h _ => subst hv; simp only [Ty.resolveIte]; exact .bot rfl h
  | mutBorrow hv hc hp hc' ihp ihc =>
    subst hv; simp only [Ty.resolveIte]
    exact .mutBorrow rfl (((cmp hp ihp).symm.trans hc).trans (cmp hc' ihc)) ihp ihc
  | resBorrow hv hc hp hf ihp ihf =>
    subst hv; simp only [Ty.resolveIte]
    exact .resBorrow rfl (((cmp hp ihp).symm.trans hc).trans (cmp hf ihf)) ihp ihf
  | resLoan hv hpc hpf hp hc hf ihp ihc ihf =>
    subst hv; simp only [Ty.resolveIte]
    exact .resLoan rfl (((cmp hp ihp).symm.trans hpc).trans (cmp hc ihc))
      (((cmp hp ihp).symm.trans hpf).trans (cmp hf ihf)) ihp ihc ihf
  | ifThenElse hv _ _ _ ih₀ ih₁ => subst hv; simp only [Ty.resolveIte]; split; exacts [ih₀, ih₁]
  | fnPtr hv hlen hC _ _ ihs ih =>
    subst hv; simp only [Ty.resolveIte]
    exact .fnPtr rfl hlen hC
      (fun k hk => by simp only [List.getElem_map, ← Ty.resolveIte_open]; exact ihs k (by simpa using hk))
      (by rw [← Ty.resolveIte_open]; exact ih)
  | @variants v T τs V T_d σ hv hτ hd hlτ hlV hσ hlen hcp hυ _ ihυ =>
    subst hv
    rw [Ty.resolveIte_variants]
    refine .variants rfl hτ hd hlτ (by simp [hlV]) hσ (fun n υs' hn' => ?_) (fun n υs' hn' k hk hk' => ?_)
      (fun n υs' hn' k hk => ?_)
    · obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn'
      simpa using hlen n υs hn
    · obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn'
      have hk₀ : k < υs.length := by simpa using hk
      simp only [List.getElem_map]
      exact (hcp n υs hn k hk₀ hk').trans (cmp (hυ n υs hn k hk₀) (ihυ n υs hn k hk₀))
    · obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn'
      have hk₀ : k < υs.length := by simpa using hk
      simp only [List.getElem_map]
      exact ihυ n υs hn k hk₀

end BorrowCheck.BC

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

variable [Adts] {W A : Type} [Worlds W A]

/-- **The share does not see the conditionals it resolves.** -/
theorem shareR_resolveIte (sym : SymbolicId → Literal.Ty → Literal.Val) {A : Type} {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape} {D : DeclCtx} {τ : Ty} (h : τ.Formed D) :
    shareR lft shp ck ca ty sym (τ.resolveIte sym) = shareR lft shp ck ca ty sym τ := by
  induction h with
  | lit | var | symbolic => simp [Ty.resolveIte]
  | ifThenElse s _ _ hsh ih₀ ih₁ =>
    simp only [Ty.resolveIte, shareR, hsh, if_true]
    split <;> assumption
  | bot => simp [Ty.resolveIte]
  | tuple _ ih => simp only [Ty.resolveIte, shareR, shareRs_eq, List.map_map]; congr 1; exact List.map_congr_left ih
  | @adt T αs τs _ hf ih =>
    simp only [Ty.resolveIte, shareR, shareRs_eq, List.map_map, List.flatMap_map, Function.comp_def,
      Ty.resolve_resolveIte]
    rw [List.map_congr_left ih, List.map_congr_left fun τ hτ => by rw [(hf τ hτ).shape_resolveIte]]
  | cons _ _ _ ih =>
    simp only [Ty.resolveIte, shareR, shareRs_eq, List.map_map, Function.comp_def]
    rw [List.map_congr_left ih]
  | box h ih | shrBorrow _ h ih => simp [Ty.resolveIte, shareR, ih, h.shape_resolveIte]
  | mutLoan _ _ ih | shrLoan _ _ ih => simp [Ty.resolveIte, shareR, ih]
  | mutBorrow _ h₁ h₂ ih₁ ih₂ => simp [Ty.resolveIte, shareR, ih₁, ih₂, h₁.shape_resolveIte, h₂.shape_resolveIte]
  | resBorrow _ _ h₁ h₂ ih₁ ih₂ => simp [Ty.resolveIte, shareR, ih₁, ih₂, h₁.shape_resolveIte, h₂.shape_resolveIte]
  | resLoan _ _ h₁ h₂ h₃ _ ih₁ ih₂ ih₃ =>
    simp [Ty.resolveIte, shareR, ih₁, ih₂, ih₃, h₂.shape_resolveIte, h₃.shape_resolveIte]
  | @fnPtr n C τs τ hs h ihs ih =>
    have e : (Ty.fnPtr n C (τs.map (Ty.resolveIte sym)) (τ.resolveIte sym)).shape = (Ty.fnPtr n C τs τ).shape := by
      simp only [Ty.shape, List.map_map, h.shape_resolveIte]; congr 1
      exact List.map_congr_left fun τ' hτ' => (hs τ' hτ').shape_resolveIte sym
    have hr := Ty.resolve_resolveIte sym (Ty.fnPtr n C τs τ)
    simp only [Ty.resolveIte] at hr
    simp only [Ty.resolveIte, shareR, e, hr]
  | variants _ _ _ ihV =>
    rw [Ty.resolveIte_variants]
    simp only [shareR]
    exact congrArg _ (shareVariants_map_optMap 0 _ ihV)

theorem shareIn_resolveIte {A : Type} (ι : Interp A) {D : DeclCtx} {T : Ty} (h : T.Formed D) :
    shareIn ι (T.resolveIte ι.sym) = shareIn ι T :=
  shareR_resolveIte ι.sym h

/-- A reading of a code: a closed well-formed BC type without symbol outside its annotations, with its naming,
    whose code (`resolve`, annotations dropped) and slot atoms are the code and whose translation is the share `s`;
    its `∅` is read as `a₀`. -/
def CodeReading (sk : Ty) (as : List A) (a₀ : A) (s : Share A BCLeaf Shape) (τ : Ty) (ρ : Option Lifetime → A) :
    Prop :=
  τ.WellFormed Adts.decls TyVarCtx.empty ∧ (τ.resolve fun _ _ => default).skel = sk ∧ τ.slots.map ρ = as ∧
    ρ none = a₀ ∧ s = shareIn (Interp.ofLft ρ) τ ∧ τ.symbolicIds = ∅

/-- `CodesOk ι w` (§70 as revised): every type variable of closed layout is realised — a reading of its code,
    without conditional outside its annotations and without `∅` slot, whose translation is the variable's share. A variable whose layout
    is not closed promises nothing. -/
def CodesOk (ι : Interp A) (_w : W) : Prop :=
  ∀ a, (ι.args.shp a).Closed → ∃ (τ : Ty) (ρ : Option Lifetime → A),
    τ.resolveIte (fun _ _ => default) = τ ∧ none ∉ τ.slots ∧
      CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) τ ρ

/-- The codes read only the type arguments and the atom of `∅`. -/
theorem CodesOk.congr {ι ι' : Interp A} {w v : W} (h : CodesOk ι w) (ha : ι'.args = ι.args)
    (h0 : ι'.lft none = ι.lft none) : CodesOk ι' v := by
  unfold CodesOk at h ⊢; rw [ha, h0]; exact h

end BorrowCheck.BL
