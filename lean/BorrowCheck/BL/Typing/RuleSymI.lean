module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleEnvI
public import BorrowCheck.BL.Typing.RuleReorgI
public import BorrowCheck.BL.Typing.RuleRvI
public import BorrowCheck.BL.Typing.RuleOpI
public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BL.Sem.PlainLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: `Reorg-FreshSymbolic`. A literal place is focused, its literal `c` read, `lit (val c)` written back, and
    the environment read again at `ι.setSym s l.shape c` with the symbol in place. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

section Pure

theorem subset_foldl_union {α : Type} (f : α → Finset SymbolicId) :
    ∀ (l : List α) (acc : Finset SymbolicId), acc ⊆ l.foldl (fun acc a => acc ∪ f a) acc
  | [], _ => subset_rfl
  | a :: l, acc => (Finset.subset_union_left).trans (subset_foldl_union f l (acc ∪ f a))

theorem mem_foldl_union {α : Type} (f : α → Finset SymbolicId) {a : α} :
    ∀ {l : List α} (acc : Finset SymbolicId), a ∈ l → f a ⊆ l.foldl (fun acc a => acc ∪ f a) acc
  | _ :: l, _, .head _ => (Finset.subset_union_right).trans (subset_foldl_union f l _)
  | _ :: l, _, .tail _ h => mem_foldl_union f (l := l) _ h

theorem not_mem_list {s : SymbolicId} {τs : List Ty} {τ : Ty}
    (hs : s ∉ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅) (hτ : τ ∈ τs) : s ∉ τ.symbolicIds :=
  fun h => hs (mem_foldl_union Ty.symbolicIds ∅ hτ h)

variable {A : Type} {lft : Option Lifetime → A} {shp : String → Shape} {ty : String → Share A BCLeaf Shape}
  {sym sym' : SymbolicId → Literal.Ty → Literal.Val}

mutual
/-- The share of a type reads the symbols only at the ones it mentions. -/
theorem shareR_sym : ∀ τ : Ty, (∀ x ∈ τ.symbolicIds, ∀ k, sym' x k = sym x k) →
    shareR lft shp ck ca ty sym' τ = shareR lft shp ck ca ty sym τ
  | .lit _, _ => rfl
  | .var _, _ => rfl
  | .bot _, _ => rfl
  | .fnPtr n C τs τ, h => by simp only [shareR]; rw [Ty.resolve_congr_sym (Ty.fnPtr n C τs τ) h]
  | .symbolic x l, h => by simp only [shareR]; rw [h x (by simp [Ty.symbolicIds])]
  | .ifThenElse x τ₀ τ₁, h => by
    simp only [shareR]
    rw [h x (by simp [Ty.symbolicIds]), shareR_sym τ₀ (fun y hy => h y (by simp [Ty.symbolicIds, hy])),
      shareR_sym τ₁ (fun y hy => h y (by simp [Ty.symbolicIds, hy]))]
  | .tuple τs, h => by
    simp only [shareR]
    rw [shareRs_sym τs (fun τ hτ y hy => h y (by rw [Ty.symbolicIds]; exact mem_foldl_union Ty.symbolicIds ∅ hτ hy))]
  | .adt _ _ τs, h => by
    have hr : ∀ τ ∈ τs, τ.resolve sym' = τ.resolve sym := fun τ hτ =>
      Ty.resolve_congr_sym τ fun y hy => h y (by rw [Ty.symbolicIds]; exact mem_foldl_union Ty.symbolicIds ∅ hτ hy)
    simp only [shareR]
    rw [shareRs_sym τs (fun τ hτ y hy => h y (by rw [Ty.symbolicIds]; exact mem_foldl_union Ty.symbolicIds ∅ hτ hy)),
      List.map_congr_left fun τ hτ => congrArg (Ty.skelIn ck) (hr τ hτ),
      List.flatMap_congr fun τ hτ => congrArg (Ty.atomsIn lft ca) (hr τ hτ)]
  | .cons _ _ _ υs, h => by
    simp only [shareR]
    rw [shareRs_sym υs (fun τ hτ y hy => h y (by rw [Ty.symbolicIds]; exact mem_foldl_union Ty.symbolicIds ∅ hτ hy))]
  | .variants _ _ V, h => by
    simp only [shareR]
    rw [shareVariants_sym 0 V (fun υs hυs τ hτ y hy => h y (Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, τ, hτ, hy⟩))]
  | .box τ, h => by simp only [shareR]; rw [shareR_sym τ (fun y hy => h y (by simpa [Ty.symbolicIds] using hy))]
  | .mutLoan _ τ, h => by simp only [shareR]; rw [shareR_sym τ (fun y hy => h y (by simpa [Ty.symbolicIds] using hy))]
  | .shrLoan _ τ, h => by simp only [shareR]; rw [shareR_sym τ (fun y hy => h y (by simpa [Ty.symbolicIds] using hy))]
  | .shrBorrow _ τ, h => by
    simp only [shareR]; rw [shareR_sym τ (fun y hy => h y (by simpa [Ty.symbolicIds] using hy))]
  | .mutBorrow _ p c, h => by
    simp only [shareR]
    rw [shareR_sym p (fun y hy => h y (by simp [Ty.symbolicIds, hy])),
      shareR_sym c (fun y hy => h y (by simp [Ty.symbolicIds, hy]))]
  | .resBorrow _ p _ q, h => by
    simp only [shareR]
    rw [shareR_sym p (fun y hy => h y (by simp [Ty.symbolicIds, hy])),
      shareR_sym q (fun y hy => h y (by simp [Ty.symbolicIds, hy]))]
  | .resLoan _ p c _ f, h => by
    simp only [shareR]
    rw [shareR_sym p (fun y hy => h y (by simp [Ty.symbolicIds, hy])),
      shareR_sym c (fun y hy => h y (by simp [Ty.symbolicIds, hy])),
      shareR_sym f (fun y hy => h y (by simp [Ty.symbolicIds, hy]))]

theorem shareRs_sym : ∀ τs : List Ty, (∀ τ ∈ τs, ∀ x ∈ τ.symbolicIds, ∀ k, sym' x k = sym x k) →
    shareRs lft shp ck ca ty sym' τs = shareRs lft shp ck ca ty sym τs
  | [], _ => rfl
  | τ :: τs, h => by
    simp only [shareRs]
    rw [shareR_sym τ (h τ List.mem_cons_self), shareRs_sym τs (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ'))]

theorem shareVariants_sym : ∀ (n : Nat) (V : List (Option (List Ty))),
    (∀ υs, some υs ∈ V → ∀ τ ∈ υs, ∀ x ∈ τ.symbolicIds, ∀ k, sym' x k = sym x k) →
    shareVariants lft shp ck ca ty sym' n V = shareVariants lft shp ck ca ty sym n V
  | _, [], _ => rfl
  | n, none :: V, h => by
    simp only [shareVariants]
    exact shareVariants_sym (n + 1) V (fun υs hυs => h υs (List.mem_cons_of_mem _ hυs))
  | n, some υs :: V, h => by
    simp only [shareVariants]
    rw [shareRs_sym υs (h υs List.mem_cons_self),
      shareVariants_sym (n + 1) V (fun υs' hυs' => h υs' (List.mem_cons_of_mem _ hυs'))]
end

variable {ι : Interp CAtom} {s : SymbolicId} {k : Literal.Ty} {c : Literal.Val}

/-- Changing what a symbol stands for leaves the types that do not mention it (every type). -/
theorem shareIn_setSym_of {τ : Ty} (h : s ∉ τ.symbolicIds) : shareIn (ι.setSym s k c) τ = shareIn ι τ :=
  shareR_sym τ fun x hx k' => Interp.setSym_sym_ne (fun e => h (by subst e; exact hx)) k'

/-- Two writes at one place of a type without the symbol, of types with one share (at `ι` and at
    `ι.setSym s k c`) and one shape, give types with one share and one shape. -/
theorem shareIn_write2 {Γ : LftCtx} {τ υ υ₁ υ₂ τ₁ τ₂ : Ty} {P : List Proj} {kk : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P kk υ Pi) (hs : s ∉ τ.symbolicIds) (hw₁ : Ty.Write τ Pi υ₁ τ₁)
    (hw₂ : Ty.Write τ Pi υ₂ τ₂) (he : shareIn ι υ₁ = shareIn (ι.setSym s k c) υ₂) (hsh : υ₁.shape = υ₂.shape) :
    shareIn ι τ₁ = shareIn (ι.setSym s k c) τ₂ ∧ τ₁.shape = τ₂.shape := by
  induction hp using Ty.PlaceProj.rec generalizing τ₁ τ₂ with
  | base _ hps' => subst hps'; rw [write_nil_inv hw₁, write_nil_inv hw₂]; exact ⟨he, hsh⟩
  | derefBox hv _ hps' _ ih =>
    subst hv hps'
    obtain ⟨τa, rfl, hwa⟩ := write_box_inv' hw₁
    obtain ⟨τb, rfl, hwb⟩ := write_box_inv' hw₂
    obtain ⟨e₁, e₂⟩ := ih (by simpa [Ty.symbolicIds] using hs) hwa hwb
    simp [e₁, e₂, Ty.shape, shapeOf_eq e₂]
  | derefMutBorrow hv _ hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τa, rfl, hwa⟩ := write_mutBorrow_inv' hw₁
    obtain ⟨τb, rfl, hwb⟩ := write_mutBorrow_inv' hw₂
    simp only [Ty.symbolicIds, Finset.mem_union, not_or] at hs
    obtain ⟨e₁, e₂⟩ := ih hs.2 hwa hwb
    simp [e₁, e₂, Ty.shape, shapeOf_eq e₂, layoutOf_eq e₂, shareIn_setSym_of hs.1]
  | derefShrBorrow hv _ hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τa, rfl, hwa⟩ := write_shrBorrow_inv hw₁
    obtain ⟨τb, rfl, hwb⟩ := write_shrBorrow_inv hw₂
    obtain ⟨e₁, e₂⟩ := ih (by simpa [Ty.symbolicIds] using hs) hwa hwb
    simp [shareIn_shrBorrow, e₁, e₂, Ty.shape, shapeOf_eq e₂, layoutOf_eq e₂]
  | enterMutLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τa, rfl, hwa⟩ := write_mutLoan_inv hw₁
    obtain ⟨τb, rfl, hwb⟩ := write_mutLoan_inv hw₂
    obtain ⟨e₁, e₂⟩ := ih (by simpa [Ty.symbolicIds] using hs) hwa hwb
    simp [e₁, e₂, Ty.shape]
  | enterShrLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τa, rfl, hwa⟩ := write_shrLoan_inv hw₁
    obtain ⟨τb, rfl, hwb⟩ := write_shrLoan_inv hw₂
    obtain ⟨e₁, e₂⟩ := ih (by simpa [Ty.symbolicIds] using hs) hwa hwb
    simp [shareIn_shrLoan, e₁, e₂, Ty.shape]
  | enterResLoan hv hps' _ _ _ ih =>
    subst hv hps'
    obtain ⟨τa, rfl, hwa⟩ := write_resLoan_inv' hw₁
    obtain ⟨τb, rfl, hwb⟩ := write_resLoan_inv' hw₂
    simp only [Ty.symbolicIds, Finset.mem_union, not_or] at hs
    obtain ⟨e₁, e₂⟩ := ih hs.1.2 hwa hwb
    simp [shareIn_resLoan_ite, e₁, e₂, Ty.shape, layoutOf_eq e₂, shareIn_setSym_of hs.1.1, shareIn_setSym_of hs.2]
  | fieldTuple hv _ hps' hi _ ih =>
    subst hv hps'
    obtain ⟨τa, rfl, hwa⟩ := write_tuple_inv hi hw₁
    obtain ⟨τb, rfl, hwb⟩ := write_tuple_inv hi hw₂
    rw [Ty.symbolicIds] at hs
    have hs' := fun τ hτ => not_mem_list hs (τ := τ) hτ
    obtain ⟨e₁, e₂⟩ := ih (hs' _ (List.getElem_mem hi)) hwa hwb
    simp only [shareIn_tuple, Ty.shape]
    refine ⟨congrArg _ (List.ext_getElem (by simp) fun j h₁ h₂ => ?_), congrArg _ (List.ext_getElem (by simp)
      fun j h₁ h₂ => ?_)⟩
    · simp only [List.getElem_map, List.getElem_set]
      split_ifs
      · exact e₁
      · exact (shareIn_setSym_of (hs' _ (List.getElem_mem _))).symm
    · simp only [List.getElem_map, List.getElem_set]
      split_ifs
      · exact e₂
      · rfl
  | fieldCons hv _ hps' hf _ ih =>
    subst hv hps'
    obtain ⟨υa, rfl, hwa⟩ := write_cons_inv hf hw₁
    obtain ⟨υb, rfl, hwb⟩ := write_cons_inv hf hw₂
    rw [Ty.symbolicIds] at hs
    have hs' := fun τ hτ => not_mem_list hs (τ := τ) hτ
    obtain ⟨e₁, -⟩ := ih (hs' _ (List.getElem_mem hf)) hwa hwb
    simp only [shareIn_cons, Ty.shape, and_true]
    have hsf : (ι.setSym s k c).shapeOf = ι.shapeOf := funext fun _ => rfl
    rw [hsf]
    congr 1
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_set]
    split_ifs
    · exact e₁
    · exact (shareIn_setSym_of (hs' _ (List.getElem_mem _))).symm

/-- A write at a path is possible with any new type once it is with one. -/
theorem write_any {τ υ τ' : Ty} {Pi : PathElems} (h : Ty.Write τ Pi υ τ') (υ' : Ty) : ∃ τ'', Ty.Write τ Pi υ' τ'' := by
  induction h using Ty.Write.rec with
  | empty e => exact ⟨υ', .empty e⟩
  | derefBox e₁ e₂ _ _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .derefBox e₁ e₂ rfl ht⟩
  | mutBorrow e₁ e₂ _ _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .mutBorrow e₁ e₂ rfl ht⟩
  | shrBorrow e₁ e₂ _ _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .shrBorrow e₁ e₂ rfl ht⟩
  | mutLoan e₁ e₂ _ _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .mutLoan e₁ e₂ rfl ht⟩
  | shrLoan e₁ e₂ _ _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .shrLoan e₁ e₂ rfl ht⟩
  | resLoan e₁ e₂ _ _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .resLoan e₁ e₂ rfl ht⟩
  | fieldTuple e₁ e₂ _ hf _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .fieldTuple e₁ e₂ rfl hf ht⟩
  | fieldCons e₁ e₂ _ hf _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, .fieldCons e₁ e₂ rfl hf ht⟩

end Pure

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

theorem envOwnI_congr2 {η : String → PLoc} {ι ι' : Interp CAtom} :
    ∀ {l₁ l₂ : List (String × Ty)}, l₁.map (fun p => (η p.1, shareIn ι p.2)) = l₂.map (fun p => (η p.1, shareIn ι' p.2)) →
      envOwnI GF D η ι ⟨l₁⟩ ⊣⊢ envOwnI GF D η ι' ⟨l₂⟩
  | [], [], _ => show (emp : T) ⊣⊢ emp from .rfl
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    unfold envOwnI
    refine BigSepL.bigSepL_cons.trans (BiEntails.trans ?_ BigSepL.bigSepL_cons.symm)
    rw [h₁, h₂]
    exact sep_congr .rfl (envOwnI_congr2 h₃)

/-- Two writes at one place of an environment without the symbol, read at `ι` and at `ι.setSym s k c`. -/
theorem envOwnI_write2 {η : String → PLoc} {ι : Interp CAtom} {s : SymbolicId} {k : Literal.Ty} {c : Literal.Val}
    {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {p : Place} {kk : Capa} {υ υ₁ υ₂ : Ty} {π : Path}
    (hs : s ∉ Ω.symbolicIds) (hp : Env.PlaceProj Γ Ω p kk υ π) (hw₁ : Env.Write Ω π υ₁ Ω₁)
    (hw₂ : Env.Write Ω π υ₂ Ω₂) (he : shareIn ι υ₁ = shareIn (ι.setSym s k c) υ₂) (hsh : υ₁.shape = υ₂.shape) :
    envOwnI GF D η ι Ω₁ ⊣⊢ envOwnI GF D η (ι.setSym s k c) Ω₂ := by
  obtain ⟨e₁, e₂, hx, hl, htp⟩ := hp
  subst e₁ e₂
  rename_i x P i τx Pi
  have hb := binding_of_pos hx hl
  obtain ⟨l⟩ := Ω
  have hs' : ∀ q ∈ l, s ∉ q.2.symbolicIds := fun q hq h => hs (by
    unfold Env.symbolicIds
    exact mem_foldl_union (fun q : String × Ty => q.2.symbolicIds) ∅ hq h)
  obtain ⟨ea, rfl, hla, hwa⟩ := hw₁
  obtain ⟨eb, rfl, hlb, hwb⟩ := hw₂
  simp only [Path.mk.injEq] at ea eb
  obtain ⟨rfl, rfl⟩ := ea
  obtain ⟨rfl, rfl⟩ := eb
  rw [hl] at hla hlb
  cases hla
  cases hlb
  rename_i τa τb
  have hxl : (x, τx) ∈ l := List.mem_of_getElem? hb
  obtain ⟨e₁, -⟩ := shareIn_write2 (ι := ι) (k := k) (c := c) htp (hs' _ hxl) hwa hwb he hsh
  have hua : Env.update ⟨l⟩ i τa = ⟨l.set i (x, τa)⟩ := by simp [Env.update, hb]
  have hub : Env.update ⟨l⟩ i τb = ⟨l.set i (x, τb)⟩ := by simp [Env.update, hb]
  rw [hua, hub]
  refine envOwnI_congr2 (List.ext_getElem (by simp) fun j h₁ h₂ => ?_)
  simp only [List.getElem_map, List.getElem_set]
  split_ifs
  · rw [e₁]
  · rw [shareIn_setSym_of (hs' _ (List.getElem_mem _))]

variable [LeafValI GF D]

/-- An owned literal place gives up its cell and the value read there. -/
theorem own_lit_move [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {ι : Interp CAtom} {l : Literal.Ty} {ℓ : PLoc} :
    RawI.ownI (GF := GF) (shareIn ι (.lit l)) ℓ ⊢@{T} upd iprop(∃ v : PL.Value,
      RawI.ownVI (GF := GF) (shareIn ι (.lit l)) v ∗ Timed.liftI (Mem.pt ℓ v)) := by
  have hC : emp ⊢@{T} completeN (GF := GF) (Loc := PLoc) (shareIn ι (.lit l)) :=
    val_completeN (GF := GF) (Loc := PLoc) (BCLeaf.lit l)
  iintro HO
  ihave HM := move (GF := GF) (τ := shareIn ι (.lit l)) (ℓ := ℓ) $$ [HO]
  · isplitl []
    · iapply hC; iempintro
    · iexact HO
  imod HM with ⟨%v, Hp, HV⟩
  imodintro
  iexists v
  iframe

/-- A cell holding a literal is owned at its singleton type. -/
theorem own_lit_putO {g : Option ℚ} {ι : Interp CAtom} {c : Literal.Val} {ℓ : PLoc} :
    Timed.liftI (Mem.pt (GF := GF) ℓ (PL.Value.lit c)) ⊢@{T} RawI.ownO g (shareIn ι (.lit (.val c))) ℓ := by
  refine sep_emp.2.trans ((sep_mono_right (ownVI_lit (GF := GF) (D := D) (c := c) (l := .val c) (.inr rfl))).trans ?_)
  exact RawI.ownO_put (g := g) (τ := shareIn ι (.lit (.val c)))

theorem lit_shape {c : Literal.Val} {l : Literal.Ty} (hc : c.HasType (.lit l)) :
    (Ty.lit (.val c)).shape = (Ty.lit l).shape := by
  rcases hc with h | h
  · cases c <;> simp [Literal.Val.toType, Literal.Val.ty] at h <;> subst h <;> simp [Ty.shape, Literal.Ty.shape, Literal.Val.ty]
  · cases h; rfl

theorem lit_symLeaf {c : Literal.Val} {l : Literal.Ty} (hc : c.HasType (.lit l)) :
    shareIn ι (Ty.lit (.val c)) = shareIn (ι.setSym s l.shape c) (.symbolic s l) := by
  rw [shareIn_lit, shareIn_symbolic, Interp.setSym_sym_self]
  have h : c.ty = l ∨ Literal.Ty.val c = l := by
    rcases hc with h | h
    · left; cases c <;> simp_all [Literal.Val.toType, Literal.Val.ty]
    · right; cases h; rfl
  unfold symLeaf
  split_ifs
  rfl

/-- `Reorg-FreshSymbolic`. -/
theorem reorgI_freshSymbolic [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (O : PlaceOracle GF D) (hX : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p : Place} {π : Path} {τ_lit : Literal.Ty}
    (hs : s ∉ Ω.symbolicIds) (hp : O.ok Γ Ω p .mut (.lit τ_lit) π)
    (hw : Env.Write Ω π (.symbolic s τ_lit) Ω')
 :
    SemReorgI GF D Δ Γ Ω Γ Ω' := by
  refine ⟨Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) hw, fun η σ ι F J hA hJ hok => ?_⟩
  have hwc : ∀ (c : Literal.Val) (Ω₁ : Env), c.HasType (.lit τ_lit) → Env.Write Ω π (.lit (.val c)) Ω₁ →
      Env.WellFormed D Δ Ω₁ := fun c Ω₁ hc hw₁ =>
    Inv.write_wf PLDecls.wf hok.wf (O.toBC hp) (by rcases hc with h | h; exacts [.literalValue rfl h.symm, h ▸ .refl]) hw₁
  obtain ⟨π₀, Pi₀⟩ := π
  have hw' := hw
  obtain ⟨e₀, -, hl₀, hwt⟩ := hw'
  refine (env_focusG O hp hok.ok (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)).trans ?_
  iintro Hcl
  imod Hcl
  ihave Hcl := clG_mono (Q := upd iprop(∃ (z : PLoc × IProp GF × PL.Value) (g : Option ℚ),
      RawI.ownVI (GF := GF) (shareIn ι (.lit τ_lit)) z.2.2 ∗ (Timed.liftI (Mem.pt z.1 z.2.2) ∗ Timed.liftI z.2.1 ∗
      (∀ (τn : Ty) (Ω₁ : Env), ⌜Env.Write Ω ⟨π₀, Pi₀⟩ τn Ω₁ ∧ ι.layoutOf τn = ι.layoutOf (.lit τ_lit) ∧
        τn.shape = (Ty.lit τ_lit).shape⌝ → Timed.liftI z.2.1 -∗ RawI.ownO g (shareIn ι τn) z.1 -∗
          upd (envOwnI GF D η ι Ω₁)) ∗ J))) (by
    iintro ⟨⟨%ℓ', %X, %g, %-, HX, HO, HB⟩, HJ⟩
    ihave HO := RawI.ownO_ownI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g) (τ := shareIn ι (.lit τ_lit)) (ℓ := ℓ') $$ HO
    imod (own_lit_move (GF := GF) (D := D) (ι := ι) (l := τ_lit) (ℓ := ℓ')) $$ HO with ⟨%v, HV, Hp⟩
    imodintro
    iexists (ℓ', X, v), g
    iframe) $$ Hcl
  imod clG_run $$ Hcl with Hcl
  ihave ⟨%z, Hcl⟩ := clG_exists hX $$ Hcl
  ihave ⟨%g, Hcl⟩ := clG_exists hX $$ Hcl
  obtain ⟨ℓ', X, v⟩ := z
  ihave ⟨%hv, Hcl⟩ := clG_lit leafLit $$ Hcl
  obtain ⟨c, rfl, hc⟩ := hv
  obtain ⟨τ₁, hwt₁⟩ := write_any hwt (.lit (.val c))
  have hw₁ : Env.Write Ω ⟨π₀, Pi₀⟩ (.lit (.val c)) (Ω.update π₀ τ₁) := by
    simp only [Path.mk.injEq] at e₀
    obtain ⟨rfl, rfl⟩ := e₀
    exact ⟨rfl, rfl, hl₀, hwt₁⟩
  have hsh := lit_shape hc
  ihave Hcl := clG_mono (Q := upd iprop(envOwnI GF D η (ι.setSym s τ_lit.shape c) Ω' ∗ J)) (by
    iintro ⟨Hp, HX, HB, HJ⟩
    ihave HO := (own_lit_putO (GF := GF) (D := D) (g := g) (ι := ι) (c := c) (ℓ := ℓ')) $$ Hp
    ihave HE := HB $$ %(Ty.lit (.val c)) %(Ω.update π₀ τ₁) %⟨hw₁, layoutOf_eq hsh, hsh⟩ HX HO
    imod HE
    imodintro
    iframe HJ
    iapply (envOwnI_write2 (η := η) (ι := ι) (k := τ_lit.shape) (c := c) hs (O.toBC hp) hw₁ hw (lit_symLeaf hc)
      (hsh.trans (by simp [Ty.shape]))).1
    iexact HE) $$ Hcl
  imod clG_run $$ Hcl with Hcl
  imodintro
  iexists ι.setSym s τ_lit.shape c
  isplitr
  · ipureintro; exact ⟨rfl, fun _ _ => rfl, rfl⟩
  · iapply (show ClG ι F Γ iprop(envOwnI GF D η (ι.setSym s τ_lit.shape c) Ω' ∗ J) ⊢
      ClG (ι.setSym s τ_lit.shape c) F Γ iprop(envOwnI GF D η (ι.setSym s τ_lit.shape c) Ω' ∗ J) from .rfl)
    iexact Hcl

end BorrowCheck.BL.RulesI
