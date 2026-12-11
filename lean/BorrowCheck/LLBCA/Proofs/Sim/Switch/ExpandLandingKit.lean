module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.ExpandTyping
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.BC.TypeDeclWellFormed
public import BorrowCheck.BC.FunDeclWellFormed

@[expose] public section

/-! # The landing kits across the simplification of the conditionals on a symbol (proof layer)

Round m19 (`reports/bc3-w1-m19.md`). `Env.expandFn s c` replaces every conditional guarded by
`s` (all recording `c`, `Env.GuardsAgree`) by its payload, at the value and at the type level.
The landing predicates of `Environment/DeepBot.lean` correspond along the path translation
`Value.trProjs s` (the `.ifThenElse` steps into such conditionals vanish). The one type-level
subtlety is the structural walk at a folded value or an ADT type: the field types of the
simplified ADT are the declared ones instantiated at the simplified arguments, which agree with
the simplified field types up to the annotations the walk never reads (`⊥` payloads, function
pointers, constructor type arguments): `BC.Ty.walkErase_m19`. -/

namespace BorrowCheck.BC

/-- Proof-only (round m19): **the walk image of a type**: the type with the annotations a
    structural walk (`Value.StructAtD`) never reads erased — the payload of a `⊥`, a function
    pointer, the type arguments of a constructor type. -/
def Ty.walkErase_m19 : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .mutBorrow α τ_p τ_c => .mutBorrow α (walkErase_m19 τ_p) (walkErase_m19 τ_c)
  | .mutLoan α τ => .mutLoan α (walkErase_m19 τ)
  | .shrBorrow α τ => .shrBorrow α (walkErase_m19 τ)
  | .shrLoan α τ => .shrLoan α (walkErase_m19 τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (walkErase_m19 τ_p) β (walkErase_m19 τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (walkErase_m19 τ_p) (walkErase_m19 τ_c) β (walkErase_m19 τ_f)
  | .box τ => .box (walkErase_m19 τ)
  | .tuple τs => .tuple (τs.map walkErase_m19)
  | .adt T αs τs => .adt T αs (τs.map walkErase_m19)
  | .cons T n _ υs => .cons T n [] (υs.map walkErase_m19)
  | .variants T _ V => .variants T [] (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map walkErase_m19))
  | .bot _ => .bot (.tuple [])
  | .fnPtr _ _ _ _ => .fnPtr 0 [] [] (.tuple [])
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (walkErase_m19 τ₀) (walkErase_m19 τ₁)

/-- The walk image of a set of variants, with the map over the variants written with
    `Option.map`. -/
theorem Ty.walkErase_variants_m19 (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.walkErase_m19 (.variants T τs V) =
      .variants T [] (V.map (Option.map (List.map Ty.walkErase_m19))) := by
  simp only [Ty.walkErase_m19, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? with
  | none => rfl
  | some => rfl

/-- A type argument looked up after a map is the mapped lookup (round m19). -/
theorem TypeDecl.tyArg_getD_map_m19 (T_d : TypeDecl) (f : Ty → Ty) (hf : ∀ a, f (.var a) = .var a)
    (τs : List Ty) (a : String) :
    f ((T_d.tyArg τs a).getD (.var a)) = (T_d.tyArg (τs.map f) a).getD (.var a) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [hf]
  | some j =>
      simp only [List.getElem?_map]
      cases τs[j]? with
      | none => simp [hf]
      | some v => rfl

/-- The symbolic identifiers of a list of types contain those of each member (round m19). -/
theorem Ty.symbolicIds_foldl_sub_m19 :
    ∀ (l : List Ty) (acc : Finset SymbolicId),
      acc ⊆ l.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc ∧
        ∀ τ ∈ l, τ.symbolicIds ⊆ l.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc
  | [], acc => ⟨subset_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | τ :: l, acc => by
      obtain ⟨h₁, h₂⟩ := Ty.symbolicIds_foldl_sub_m19 l (acc ∪ τ.symbolicIds)
      refine ⟨Finset.subset_union_left.trans h₁, fun τ' hτ' => ?_⟩
      rcases List.mem_cons.mp hτ' with rfl | hτ'
      · exact Finset.subset_union_right.trans h₁
      · exact h₂ τ' hτ'

/-- A member of a list of types without symbolic identifiers has none (round m19). -/
theorem Ty.symbolicIds_of_foldl_m19 {l : List Ty} {τ : Ty} (hτ : τ ∈ l)
    (h : l.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ = ∅) : τ.symbolicIds = ∅ :=
  Finset.subset_empty.mp (h ▸ (Ty.symbolicIds_foldl_sub_m19 l ∅).2 τ hτ)

/-- **The walk image of an instantiation only depends on the walk images of the type
    arguments** (round m19). -/
theorem Ty.walkErase_substDecl_congr_m19 (T_d : TypeDecl) (L : List (Option LftVar))
    {τs τs' : List Ty} (h : τs.map Ty.walkErase_m19 = τs'.map Ty.walkErase_m19) (f : Ty) :
    (f.substDecl T_d L τs).walkErase_m19 = (f.substDecl T_d L τs').walkErase_m19 := by
  suffices key : ∀ (f : Ty) (L : List (Option LftVar)),
      (f.substDecl T_d L τs).walkErase_m19 = (f.substDecl T_d L τs').walkErase_m19 from key f L
  intro f
  apply Ty.rec
    (motive_1 := fun f => ∀ L : List (Option LftVar),
      (f.substDecl T_d L τs).walkErase_m19 = (f.substDecl T_d L τs').walkErase_m19)
    (motive_2 := fun fs => ∀ L : List (Option LftVar),
      (fs.map (Ty.substDecl T_d L τs)).map Ty.walkErase_m19 =
        (fs.map (Ty.substDecl T_d L τs')).map Ty.walkErase_m19)
    (motive_3 := fun V => ∀ fs, some fs ∈ V → ∀ L : List (Option LftVar),
      (fs.map (Ty.substDecl T_d L τs)).map Ty.walkErase_m19 =
        (fs.map (Ty.substDecl T_d L τs')).map Ty.walkErase_m19)
    (motive_4 := fun fs? => ∀ fs, fs? = some fs → ∀ L : List (Option LftVar),
      (fs.map (Ty.substDecl T_d L τs)).map Ty.walkErase_m19 =
        (fs.map (Ty.substDecl T_d L τs')).map Ty.walkErase_m19)
    (t := f)
  case lit | symbolic => intros; simp only [Ty.substDecl]
  case var =>
    intro a L
    have hv : ∀ a, Ty.walkErase_m19 (.var a) = .var a := fun _ => by simp [Ty.walkErase_m19]
    simp only [Ty.substDecl]
    rw [TypeDecl.tyArg_getD_map_m19 T_d Ty.walkErase_m19 hv τs a,
      TypeDecl.tyArg_getD_map_m19 T_d Ty.walkErase_m19 hv τs' a, h]
  case tuple =>
    intro vs ih L
    simp only [Ty.substDecl, Ty.walkErase_m19, List.map_map] at ih ⊢
    rw [ih L]
  case mutBorrow =>
    intro α p q ihp ihq L
    simp only [Ty.substDecl, Ty.walkErase_m19, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih L
    simp only [Ty.substDecl, Ty.walkErase_m19, ih]
  case resBorrow =>
    intro α p β f ihp ihf L
    simp only [Ty.substDecl, Ty.walkErase_m19, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf L
    simp only [Ty.substDecl, Ty.walkErase_m19, ihp, ihq, ihf]
  case box =>
    intro v ih L
    simp only [Ty.substDecl, Ty.walkErase_m19, ih]
  case adt =>
    intro T αs vs ih L
    simp only [Ty.substDecl, Ty.walkErase_m19, List.map_map] at ih ⊢
    rw [ih L]
  case cons =>
    intro T n vs ws _ ihw L
    simp only [Ty.substDecl, Ty.walkErase_m19, List.map_map] at ihw ⊢
    rw [ihw L]
  case bot | fnPtr => intros; simp only [Ty.substDecl, Ty.walkErase_m19]
  case ifThenElse =>
    intro s v w ihv ihw L
    simp only [Ty.substDecl, Ty.walkErase_m19, ihv, ihw]
  case variants =>
    intro T vs V _ ihV L
    rw [Ty.substDecl_variants, Ty.substDecl_variants, Ty.walkErase_variants_m19,
      Ty.walkErase_variants_m19, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro ws hws
    simpa only [List.map_map] using ihV ws hws L
  case nil => intro L; rfl
  case cons =>
    intro v vs ih ihs L
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- **Simplifying an instantiation of a declared type is instantiating at the simplified
    arguments, up to the walk image** (round m19): a declared field type carries no symbolic
    identifier (`TypeDecl.Consistent`), so no conditional of its own. -/
theorem Ty.walkErase_expand_substDecl_m19 (s : SymbolicId) (c : Bool) (T_d : TypeDecl)
    (τs : List Ty) (f : Ty) (hf : f.symbolicIds = ∅) (L : List (Option LftVar)) :
    ((f.substDecl T_d L τs).expandFn s c).walkErase_m19 =
      (f.substDecl T_d L (τs.map (Ty.expandFn s c))).walkErase_m19 := by
  suffices key : ∀ (f : Ty), f.symbolicIds = ∅ → ∀ L : List (Option LftVar),
      ((f.substDecl T_d L τs).expandFn s c).walkErase_m19 =
        (f.substDecl T_d L (τs.map (Ty.expandFn s c))).walkErase_m19 from key f hf L
  intro f
  apply Ty.rec
    (motive_1 := fun f => f.symbolicIds = ∅ → ∀ L : List (Option LftVar),
      ((f.substDecl T_d L τs).expandFn s c).walkErase_m19 =
        (f.substDecl T_d L (τs.map (Ty.expandFn s c))).walkErase_m19)
    (motive_2 := fun fs => (∀ f ∈ fs, f.symbolicIds = ∅) → ∀ L : List (Option LftVar),
      ((fs.map (Ty.substDecl T_d L τs)).map (Ty.expandFn s c)).map Ty.walkErase_m19 =
        (fs.map (Ty.substDecl T_d L (τs.map (Ty.expandFn s c)))).map Ty.walkErase_m19)
    (motive_3 := fun V => ∀ fs, some fs ∈ V → (∀ f ∈ fs, f.symbolicIds = ∅) →
      ∀ L : List (Option LftVar),
      ((fs.map (Ty.substDecl T_d L τs)).map (Ty.expandFn s c)).map Ty.walkErase_m19 =
        (fs.map (Ty.substDecl T_d L (τs.map (Ty.expandFn s c)))).map Ty.walkErase_m19)
    (motive_4 := fun fs? => ∀ fs, fs? = some fs → (∀ f ∈ fs, f.symbolicIds = ∅) →
      ∀ L : List (Option LftVar),
      ((fs.map (Ty.substDecl T_d L τs)).map (Ty.expandFn s c)).map Ty.walkErase_m19 =
        (fs.map (Ty.substDecl T_d L (τs.map (Ty.expandFn s c)))).map Ty.walkErase_m19)
    (t := f)
  case lit => intros; simp only [Ty.substDecl, Ty.expandFn]
  case var =>
    intro a _ L
    have hv : ∀ a, Ty.expandFn s c (.var a) = .var a := fun _ => by simp [Ty.expandFn]
    simp only [Ty.substDecl]
    rw [TypeDecl.tyArg_getD_map_m19 T_d (Ty.expandFn s c) hv τs a]
  case tuple =>
    intro vs ih hf L
    simp only [Ty.symbolicIds] at hf
    have h := ih (fun f hf' => Ty.symbolicIds_of_foldl_m19 hf' hf) L
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, List.map_map] at h ⊢
    rw [h]
  case mutBorrow =>
    intro α p q ihp ihq hf L
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hf
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, ihp hf.1, ihq hf.2]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih hf L
    simp only [Ty.symbolicIds] at hf
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, ih hf]
  case resBorrow =>
    intro α p β f ihp ihf hf L
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hf
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, ihp hf.1, ihf hf.2]
  case resLoan =>
    intro α p q β f ihp ihq ihf hf L
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hf
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, ihp hf.1.1, ihq hf.1.2, ihf hf.2]
  case box =>
    intro v ih hf L
    simp only [Ty.symbolicIds] at hf
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, ih hf]
  case adt =>
    intro T αs vs ih hf L
    simp only [Ty.symbolicIds] at hf
    have h := ih (fun f hf' => Ty.symbolicIds_of_foldl_m19 hf' hf) L
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, List.map_map] at h ⊢
    rw [h]
  case cons =>
    intro T n vs ws _ ihw hf L
    simp only [Ty.symbolicIds] at hf
    have h := ihw (fun f hf' => Ty.symbolicIds_of_foldl_m19 hf' hf) L
    simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19, List.map_map] at h ⊢
    rw [h]
  case bot | fnPtr => intros; simp only [Ty.substDecl, Ty.expandFn, Ty.walkErase_m19]
  case symbolic =>
    intro s' l hf
    simp [Ty.symbolicIds] at hf
  case ifThenElse =>
    intro s' v w _ _ hf
    simp [Ty.symbolicIds] at hf
  case variants =>
    intro T vs V _ ihV hf L
    have hfV : ∀ ws, some ws ∈ V → ∀ f ∈ ws, f.symbolicIds = ∅ := by
      intro ws hws f hfw
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      have hmem : x ∈ (Ty.variants T vs V).symbolicIds :=
        Ty.mem_symbolicIds_variants.mpr ⟨ws, hws, f, hfw, hx⟩
      rw [hf] at hmem
      simp at hmem
    rw [Ty.substDecl_variants, Ty.expandFn_variants, Ty.substDecl_variants,
      Ty.walkErase_variants_m19, Ty.walkErase_variants_m19]
    simp only [Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro ws hws
    simpa only [List.map_map] using ihV ws hws (hfV ws hws) L
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs hf L
    simp only [List.map_cons, ih (hf v List.mem_cons_self) L,
      ihs (fun f hf' => hf f (List.mem_cons_of_mem v hf')) L]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- The fields of a constructor of a consistent declaration carry no symbolic identifier
    (round m19). -/
theorem TypeDecl.ctor_symbolicIds_m19 {T_d : TypeDecl} (h : T_d.Consistent) (n : Nat) :
    ∀ τ ∈ (T_d.ctor n).types, τ.symbolicIds = ∅ := by
  intro τ hτ
  unfold TypeDecl.ctor at hτ
  cases hc : T_d.constructors[n]? with
  | none =>
      rw [hc] at hτ
      simp [Constructor.types] at hτ
  | some C =>
      rw [hc] at hτ
      exact h.2.2.2.2.2.2.2.2.2.2 C (List.mem_of_getElem? hc) τ hτ

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Equal maps have elements with equal images at the same index (round m19). -/
theorem List.getElem?_of_map_eq_m19 {α β : Type} {f : α → β} {l l' : List α} {i : Nat} {x : α}
    (h : l'.map f = l.map f) (hi : l[i]? = some x) : ∃ x', l'[i]? = some x' ∧ f x' = f x := by
  have h' := congrArg (·[i]?) h
  simp only [List.getElem?_map, hi, Option.map_some] at h'
  obtain ⟨x', hx', hfx⟩ := Option.map_eq_some_iff.mp h'
  exact ⟨x', hx', hfx⟩

/-- The field types of a declaration only depend, up to the walk image, on the walk images of
    the type arguments (round m19). -/
theorem BC.TypeDecl.fieldTypesExists_walkErase_m19 (T_d : BC.TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) {τs τs' : List BC.Ty} (γs : List (Option Lifetime))
    (h : τs'.map BC.Ty.walkErase_m19 = τs.map BC.Ty.walkErase_m19) {k : Nat} {τ : BC.Ty}
    (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) :
    ∃ τ', (T_d.fieldTypesExists n αs τs' γs)[k]? = some τ' ∧
      τ'.walkErase_m19 = τ.walkErase_m19 := by
  rw [BC.TypeDecl.fieldTypesExists_eq_substDecl] at hk ⊢
  rw [List.getElem?_map] at hk ⊢
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hk
  exact ⟨_, by rw [hf]; rfl, BC.Ty.walkErase_substDecl_congr_m19 _ _ h f⟩

/-- The declared field types are the field types without existential instances. -/
theorem Value.fieldTypes_getElem?_nil_m637S (T_d : BC.TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (k : Nat) :
    (T_d.fieldTypes n αs τs)[k]? = (T_d.fieldTypesExists n αs τs [])[k]? := by
  rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
    BC.TypeDecl.fieldTypesExists_replicate_none]

/-- **A walk only reads the walk image of its type** (round m19). -/
theorem Value.StructAtD.walkErase_m19 {lt : Bool} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v τ P u) :
    ∀ {τ' : BC.Ty}, τ'.walkErase_m19 = τ.walkErase_m19 →
      ∃ u', Value.StructAtD D lt v τ' P u' ∧ u'.walkErase_m19 = u.walkErase_m19 := by
  induction h with
  | nil => exact fun {τ'} hτ => ⟨τ', .nil, hτ⟩
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt _ _ ih₀ ih₁ =>
      intro τ' hτ
      cases τ' with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.ifThenElse.injEq] at hτ
          obtain ⟨rfl, h₀, h₁⟩ := hτ
          obtain ⟨u₀, hu₀, he₀⟩ := ih₀ h₀
          obtain ⟨u₁, hu₁, he₁⟩ := ih₁ h₁
          cases u₀ with
          | bot B₀ =>
              cases u₁ with
              | bot B₁ => exact ⟨_, .tyIte hlt hu₀ hu₁, by simp [BC.Ty.walkErase_m19]⟩
              | _ => simp [BC.Ty.walkErase_m19] at he₁
          | _ => simp [BC.Ty.walkErase_m19] at he₀
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | botBelow hlt =>
      intro τ' hτ
      cases τ' with
      | bot A' => exact ⟨_, .botBelow hlt, by simp [BC.Ty.walkErase_m19]⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | tyMutLoan hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | mutLoan α' τ₀ =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.mutLoan.injEq] at hτ
          obtain ⟨rfl, h₀⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .tyMutLoan hlt hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | tyShrLoan hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | shrLoan α' τ₀ =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.shrLoan.injEq] at hτ
          obtain ⟨rfl, h₀⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .tyShrLoan hlt hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | tyMutLoanE _ ih =>
      intro τ' hτ
      cases τ' with
      | mutLoan α' τ₀ =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.mutLoan.injEq] at hτ
          obtain ⟨rfl, h₀⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .tyMutLoanE hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | tyShrLoanE _ ih =>
      intro τ' hτ
      cases τ' with
      | shrLoan α' τ₀ =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.shrLoan.injEq] at hτ
          obtain ⟨rfl, h₀⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .tyShrLoanE hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | tyResLoan hlt hres _ ih =>
      intro τ' hτ
      cases τ' with
      | resLoan α' p' c' β' f' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.resLoan.injEq] at hτ
          obtain ⟨rfl, -, -, rfl, h₀⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .tyResLoan hlt hres hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | resLoanCur hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | resLoan α' p' c' β' f' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.resLoan.injEq] at hτ
          obtain ⟨rfl, -, h₀, rfl, -⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .resLoanCur hlt hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | @ite s b w τ_i_0 τ'' τ₀ τ₁ u P _ ih =>
      intro τ' hτ
      cases τ' with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.ifThenElse.injEq] at hτ
          obtain ⟨rfl, h₀, h₁⟩ := hτ
          have hb : (if b then τ₀' else τ₁').walkErase_m19 =
              (if b then τ₀ else τ₁).walkErase_m19 := by
            cases b with
            | true => exact h₀
            | false => exact h₁
          obtain ⟨u', hu', he⟩ := ih hb
          exact ⟨u', .ite hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | vIte _ ih =>
      intro τ' hτ
      obtain ⟨u', hu', he⟩ := ih hτ
      exact ⟨u', .vIte hu', he⟩
  | vLoan hl hsp hres _ ih =>
      intro τ' hτ
      obtain ⟨u', hu', he⟩ := ih hτ
      exact ⟨u', .vLoan hl hsp hres hu', he⟩
  | box _ ih =>
      intro τ' hτ
      cases τ' with
      | box τ₀ =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.box.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ
          exact ⟨u', .box hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | mutBorrow _ ih =>
      intro τ' hτ
      cases τ' with
      | mutBorrow β' p' c' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.mutBorrow.injEq] at hτ
          obtain ⟨rfl, -, h₀⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .mutBorrow hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | resBorrow hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | resBorrow α' c' β' f' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.resBorrow.injEq] at hτ
          obtain ⟨rfl, h₀, rfl, -⟩ := hτ
          obtain ⟨u', hu', he⟩ := ih h₀
          exact ⟨u', .resBorrow hlt hu', he⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | tuple hwi hτi _ ih =>
      intro τ' hτ
      cases τ' with
      | tuple τs' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.tuple.injEq] at hτ
          obtain ⟨τi', hτi', he⟩ := List.getElem?_of_map_eq_m19 hτ hτi
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .tuple hwi hτi' hu', he'⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | cons hwk hυ _ ih =>
      intro τ' hτ
      cases τ' with
      | cons T' n' τs'' υs' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.cons.injEq] at hτ
          obtain ⟨rfl, rfl, -, hυs⟩ := hτ
          obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυ
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .cons hwk hυ' hu', he'⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | variants hltV hnV hwk hυ _ ih =>
      intro τ' hτ
      cases τ' with
      | variants T' τs'' V' =>
          rw [BC.Ty.walkErase_variants_m19, BC.Ty.walkErase_variants_m19,
            BC.Ty.variants.injEq] at hτ
          obtain ⟨rfl, -, hV⟩ := hτ
          obtain ⟨υs', hnV', hυs⟩ := BC.Variants.lookup_of_map_optMap_eq hV hnV
          obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυ
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .variants hltV hnV' hwk hυ' hu', he'⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ
  | vField hltV hwk hυ _ ih =>
      intro τ' hτ
      cases hυ with
      | variants hnV hυk =>
          cases τ' with
          | variants T' τs'' V' =>
              rw [BC.Ty.walkErase_variants_m19, BC.Ty.walkErase_variants_m19,
                BC.Ty.variants.injEq] at hτ
              obtain ⟨rfl, -, hV⟩ := hτ
              obtain ⟨υs', hnV', hυs⟩ := BC.Variants.lookup_of_map_optMap_eq hV hnV
              obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυk
              obtain ⟨u', hu', he'⟩ := ih he
              exact ⟨u', .vField hltV hwk (.variants hnV' hυ') hu', he'⟩
          | _ => simp [BC.Ty.walkErase_m19] at hτ
      | cons hυk =>
          cases τ' with
          | cons T' n' τs'' υs' =>
              simp only [BC.Ty.walkErase_m19, BC.Ty.cons.injEq] at hτ
              obtain ⟨rfl, rfl, -, hυs⟩ := hτ
              obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυk
              obtain ⟨u', hu', he'⟩ := ih he
              exact ⟨u', .vField hltV hwk (.cons hυ') hu', he'⟩
          | _ => simp [BC.Ty.walkErase_m19] at hτ
      | @adt T_d αsT τsT _ hT hτk =>
          cases τ' with
          | adt T' αs' τsT' =>
              simp only [BC.Ty.walkErase_m19, BC.Ty.adt.injEq] at hτ
              obtain ⟨rfl, rfl, hτs⟩ := hτ
              rw [Value.fieldTypes_getElem?_nil_m637S] at hτk
              obtain ⟨τk', hτk', he⟩ :=
                BC.TypeDecl.fieldTypesExists_walkErase_m19 T_d _ αsT _ hτs hτk
              rw [← Value.fieldTypes_getElem?_nil_m637S] at hτk'
              obtain ⟨u', hu', he'⟩ := ih he
              exact ⟨u', .vField hltV hwk (.adt hT hτk') hu', he'⟩
          | _ => simp [BC.Ty.walkErase_m19] at hτ
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτk _ ih =>
      intro τ' hτ
      cases τ' with
      | adt T' αs' τsT' =>
          simp only [BC.Ty.walkErase_m19, BC.Ty.adt.injEq] at hτ
          obtain ⟨rfl, rfl, hτs⟩ := hτ
          obtain ⟨τk', hτk', he⟩ :=
            BC.TypeDecl.fieldTypesExists_walkErase_m19 T_d n αsT _ hτs hτk
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .adt hT hwk hτk' hu', he'⟩
      | _ => simp [BC.Ty.walkErase_m19] at hτ

/-! ### Values across the simplification -/

/-- Simplification keeps holding a live reservation (round m19). -/
theorem Value.holdsLiveRes_expandFn_m19 (s : SymbolicId) (c : Bool) :
    ∀ v : Value, (v.expandFn s c).HoldsLiveRes ↔ v.HoldsLiveRes
  | .shrLoan vis ℓ α m => by
      simp only [Value.expandFn, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_expandFn_m19 s c m
  | .fakeMutLoan α m => by
      simp only [Value.expandFn, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_expandFn_m19 s c m
  | .ifThenElse s' b m τ τ' => by
      by_cases h : s = s'
      · subst h
        simp only [Value.expandFn, ↓reduceIte, Value.HoldsLiveRes]
        exact Value.holdsLiveRes_expandFn_m19 s c m
      · simp only [Value.expandFn, h, ↓reduceIte, Value.HoldsLiveRes]
        exact Value.holdsLiveRes_expandFn_m19 s c m
  | .resLoan res .. => by
      cases res with
      | true => simp [Value.expandFn, Value.HoldsLiveRes]
      | false => simp [Value.expandFn, Value.HoldsLiveRes]
  | .deadMutBorrow _ _ _ _ _ o => by
      cases o with
      | none => simp [Value.expandFn, Value.HoldsLiveRes]
      | some => simp [Value.expandFn, Value.HoldsLiveRes]
  | .deadShrBorrow _ _ _ o => by
      cases o with
      | none => simp [Value.expandFn, Value.HoldsLiveRes]
      | some => simp [Value.expandFn, Value.HoldsLiveRes]
  | .bot o _ => by
      cases o with
      | none => simp [Value.expandFn, Value.HoldsLiveRes]
      | some => simp [Value.expandFn, Value.HoldsLiveRes]
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan .. | .shrBorrow ..
  | .resBorrow .. | .activatedResBorrow .. | .cyclicResBorrow .. | .activatedResLoan ..
  | .cyclicResLoan .. | .box .. | .adt .. | .variants .. | .fnPtr .. => by
      simp [Value.expandFn, Value.HoldsLiveRes]

/-- Away from a guard, simplification keeps being a live reservation (round m19). -/
theorem Value.isLiveRes_expandFn_m19 {s : SymbolicId} {c : Bool} {v : Value}
    (hv : ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ) :
    (v.expandFn s c).IsLiveRes ↔ v.IsLiveRes := by
  cases v with
  | resLoan res =>
      cases res with
      | true => simp [Value.expandFn, Value.IsLiveRes]
      | false => simp [Value.expandFn, Value.IsLiveRes]
  | ifThenElse s' b w τ τ' =>
      have hs : s ≠ s' := fun h => hv b w τ τ' (by rw [h])
      simp [Value.expandFn, hs, Value.IsLiveRes]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.expandFn, Value.IsLiveRes]
      | some => simp [Value.expandFn, Value.IsLiveRes]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.expandFn, Value.IsLiveRes]
      | some => simp [Value.expandFn, Value.IsLiveRes]
  | bot o _ =>
      cases o with
      | none => simp [Value.expandFn, Value.IsLiveRes]
      | some => simp [Value.expandFn, Value.IsLiveRes]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr =>
      simp [Value.expandFn, Value.IsLiveRes]

/-- A node with a child is no guard when the child is not reached by `.ifThenElse` (round m19). -/
theorem Value.not_guard_of_childAt_m19 {s : SymbolicId} {v w : Value} {e : PathElem}
    (hc : v.childAt e = some w) (he : e ≠ .ifThenElse) :
    ∀ b w' τ_i_0 τ, v ≠ .ifThenElse s b w' τ_i_0 τ := by
  rintro b w' τ_i_0 τ rfl
  cases e with
  | ifThenElse => exact he rfl
  | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc

/-- A conditional on another symbol is no guard (round m19). -/
theorem Value.ite_not_guard_m19 {s s' : SymbolicId} (hs : s ≠ s') {b : Bool} {w : Value}
    {τ_i_0 τ : BC.Ty} : ∀ b₁ w₁ τ₁ τ₂, Value.ifThenElse s' b w τ_i_0 τ ≠
      .ifThenElse s b₁ w₁ τ₁ τ₂ := fun _ _ _ _ he => by
  cases he
  exact hs rfl

/-- **A walk to a `⊥` of a value is one of its simplification**, along the translated path, at the
    simplified type (round m19). -/
theorem Value.StructAtD.expandFn_m19 (hD : D.WellFormed) {s : SymbolicId} {c : Bool}
    {v : Value} {τ u : BC.Ty} {P : PathElems} (h : Value.StructAtD D true v τ P u) :
    v.GuardsAgree s c → ∃ u', Value.StructAtD D true (v.expandFn s c) (τ.expandFn s c)
      (Value.trProjs s v P) u' ∧ ∀ A, u = .bot A → ∃ A', u' = .bot A' := by
  induction h with
  | @nil v τ =>
      intro _
      exact ⟨_, .nil, fun A hA => ⟨A, by rw [hA]; simp [BC.Ty.expandFn]⟩⟩
  | @tyIte v s' τ₀ τ₁ A₀ A₁ P hlt _ _ ih₀ ih₁ =>
      intro hg
      by_cases hs : s = s'
      · subst hs
        cases c with
        | true =>
            obtain ⟨u', hu', hb⟩ := ih₀ hg
            obtain ⟨A', rfl⟩ := hb A₀ rfl
            exact ⟨_, by simpa [BC.Ty.expandFn] using hu', fun _ _ => ⟨A', rfl⟩⟩
        | false =>
            obtain ⟨u', hu', hb⟩ := ih₁ hg
            obtain ⟨A', rfl⟩ := hb A₁ rfl
            exact ⟨_, by simpa [BC.Ty.expandFn] using hu', fun _ _ => ⟨A', rfl⟩⟩
      · obtain ⟨u₀, hu₀, hb₀⟩ := ih₀ hg
        obtain ⟨u₁, hu₁, hb₁⟩ := ih₁ hg
        obtain ⟨B₀, rfl⟩ := hb₀ A₀ rfl
        obtain ⟨B₁, rfl⟩ := hb₁ A₁ rfl
        refine ⟨_, ?_, fun _ _ => ⟨B₀, rfl⟩⟩
        simp only [BC.Ty.expandFn, hs, ↓reduceIte]
        exact .tyIte hlt hu₀ hu₁
  | botBelow hlt =>
      intro _
      exact ⟨_, by simpa [BC.Ty.expandFn] using .botBelow hlt, fun _ _ => ⟨_, rfl⟩⟩
  | tyMutLoan hlt _ ih =>
      intro hg
      obtain ⟨u', hu', hb⟩ := ih hg
      exact ⟨u', by simpa [BC.Ty.expandFn] using .tyMutLoan hlt hu', hb⟩
  | tyShrLoan hlt _ ih =>
      intro hg
      obtain ⟨u', hu', hb⟩ := ih hg
      exact ⟨u', by simpa [BC.Ty.expandFn] using .tyShrLoan hlt hu', hb⟩
  | tyMutLoanE _ ih =>
      intro hg
      obtain ⟨u', hu', hb⟩ := ih hg
      exact ⟨u', by simpa [BC.Ty.expandFn] using .tyMutLoanE hu', hb⟩
  | tyShrLoanE _ ih =>
      intro hg
      obtain ⟨u', hu', hb⟩ := ih hg
      exact ⟨u', by simpa [BC.Ty.expandFn] using .tyShrLoanE hu', hb⟩
  | @tyResLoan v α τ_p τ_c β τ_f u P hlt hres _ ih =>
      intro hg
      obtain ⟨u', hu', hb⟩ := ih hg
      have hres' : ¬ (v.expandFn s c).HoldsLiveRes := fun h =>
        hres ((Value.holdsLiveRes_expandFn_m19 s c v).mp h)
      exact ⟨u', by simpa [BC.Ty.expandFn] using .tyResLoan hlt hres' hu', hb⟩
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt _ ih =>
      intro hg
      obtain ⟨u', hu', hb⟩ := ih (hg.child (e := .loan) rfl)
      refine ⟨u', ?_, hb⟩
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 (e := .loan) rfl
        (by simp)) rfl]
      simpa [Value.expandFn, BC.Ty.expandFn] using .resLoanCur hlt hu'
  | @ite s' b w τ_i_0 τ'' τ₀ τ₁ u P _ ih =>
      intro hg
      obtain ⟨u', hu', hbu⟩ := ih (hg.child (e := .ifThenElse) rfl)
      by_cases hs : s = s'
      · subst hs
        have hb' : b = c := hg (.base rfl rfl)
        subst hb'
        refine ⟨u', ?_, hbu⟩
        rw [Value.trProjs_cons_guard]
        cases b with
        | true => simpa [Value.expandFn, BC.Ty.expandFn] using hu'
        | false => simpa [Value.expandFn, BC.Ty.expandFn] using hu'
      · refine ⟨u', ?_, hbu⟩
        rw [Value.trProjs_cons_of_ne (Value.ite_not_guard_m19 hs) rfl]
        simp only [Value.expandFn, BC.Ty.expandFn, hs, ↓reduceIte]
        refine .ite ?_
        cases b with
        | true => simpa using hu'
        | false => simpa using hu'
  | @vIte s' b w τ_i_0 τ'' τ u P _ ih =>
      intro hg
      obtain ⟨u', hu', hbu⟩ := ih (hg.child (e := .ifThenElse) rfl)
      by_cases hs : s = s'
      · subst hs
        refine ⟨u', ?_, hbu⟩
        rw [Value.trProjs_cons_guard]
        simpa [Value.expandFn] using hu'
      · refine ⟨u', ?_, hbu⟩
        rw [Value.trProjs_cons_of_ne (Value.ite_not_guard_m19 hs) rfl]
        simp only [Value.expandFn, hs, ↓reduceIte]
        exact .vIte hu'
  | @vLoan v w τ u P hl hsp hres _ ih =>
      intro hg
      obtain ⟨u', hu', hbu⟩ := ih (hg.child hl)
      have hv := Value.not_guard_of_childAt_m19 (s := s) hl (by simp)
      refine ⟨u', ?_, hbu⟩
      rw [Value.trProjs_cons_of_ne hv hl]
      refine .vLoan (by rw [Value.childAt_expand s c v _ hv, hl]; rfl) (fun h => by cases h)
        (fun h => hres ((Value.isLiveRes_expandFn_m19 hv).mp h)) hu'
  | @box w τ u P _ ih =>
      intro hg
      obtain ⟨u', hu', hbu⟩ := ih (hg.child (e := .deref) rfl)
      refine ⟨u', ?_, hbu⟩
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 (e := .deref) rfl (by simp))
        rfl]
      simpa [Value.expandFn, BC.Ty.expandFn] using .box hu'
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P _ ih =>
      intro hg
      obtain ⟨u', hu', hbu⟩ := ih (hg.child (e := .deref) rfl)
      refine ⟨u', ?_, hbu⟩
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 (e := .deref) rfl (by simp))
        rfl]
      simpa [Value.expandFn, BC.Ty.expandFn] using .mutBorrow hu'
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P hlt _ ih =>
      intro hg
      obtain ⟨u', hu', hbu⟩ := ih (hg.child (e := .deref) rfl)
      refine ⟨u', ?_, hbu⟩
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 (e := .deref) rfl (by simp))
        rfl]
      simpa [Value.expandFn, BC.Ty.expandFn] using .resBorrow hlt hu'
  | @tuple ws τs i w τ u P hwi hτ _ ih =>
      intro hg
      have hc : (Value.tuple ws).childAt (.field i) = some w := by simpa [Value.childAt] using hwi
      obtain ⟨u', hu', hbu⟩ := ih (hg.child hc)
      refine ⟨u', ?_, hbu⟩
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 hc (by simp)) hc]
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .tuple (by rw [List.getElem?_map, hwi]; rfl) (by rw [List.getElem?_map, hτ]; rfl) hu'
  | @cons T n cn hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ _ ih =>
      intro hg
      have hc : (Value.adt T n cn hd τs' vs ηs ζ φ).childAt (.field k) = some w := by
        simpa [Value.childAt] using hwk
      obtain ⟨u', hu', hbu⟩ := ih (hg.child hc)
      refine ⟨u', ?_, hbu⟩
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 hc (by simp)) hc]
      simp only [Value.expandFn, BC.Ty.expandFn]
      exact .cons (by rw [List.getElem?_map, hwk]; rfl) (by rw [List.getElem?_map, hυ]; rfl) hu'
  | @variants T n cn hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ _ ih =>
      intro hg
      have hc : (Value.adt T n cn hd τs' vs ηs ζ φ).childAt (.field k) = some w := by
        simpa [Value.childAt] using hwk
      obtain ⟨u', hu', hbu⟩ := ih (hg.child hc)
      refine ⟨u', ?_, hbu⟩
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 hc (by simp)) hc]
      rw [BC.Ty.expandFn_variants]
      simp only [Value.expandFn]
      exact .variants hltV (by rw [BC.Variants.lookup_map_optMap, hnV]; rfl)
        (by rw [List.getElem?_map, hwk]; rfl) (by rw [List.getElem?_map, hυ]; rfl) hu'
  | @vField T n τsF vs VF τF k w υ u P hltV hwk hυ _ ih =>
      intro hg
      have hc : (Value.variants T n τsF vs VF).childAt (.field k) = some w := by
        simpa [Value.childAt] using hwk
      obtain ⟨u', hu', hbu⟩ := ih (hg.child hc)
      have hwk' : (vs.map (Value.expandFn s c))[k]? = some (w.expandFn s c) := by
        rw [List.getElem?_map, hwk]; rfl
      rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 hc (by simp)) hc]
      cases hυ with
      | variants hnV hυk =>
          refine ⟨u', ?_, hbu⟩
          rw [BC.Ty.expandFn_variants]
          simp only [Value.expandFn]
          exact .vField hltV hwk' (.variants (by rw [BC.Variants.lookup_map_optMap, hnV]; rfl)
            (by rw [List.getElem?_map, hυk]; rfl)) hu'
      | cons hυk =>
          refine ⟨u', ?_, hbu⟩
          simp only [Value.expandFn, BC.Ty.expandFn]
          exact .vField hltV hwk' (.cons (by rw [List.getElem?_map, hυk]; rfl)) hu'
      | @adt T_d αsT τsT _ hT hτk =>
          have hcons : T_d.Consistent := by
            obtain ⟨hc', -⟩ := hD.1 T_d hT.mem
            exact hc'
          rw [Value.fieldTypes_getElem?_nil_m637S, BC.TypeDecl.fieldTypesExists_eq_substDecl,
            List.getElem?_map] at hτk
          obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hτk
          have hfs : f.symbolicIds = ∅ :=
            BC.TypeDecl.ctor_symbolicIds_m19 hcons n f (List.mem_of_getElem? hf)
          have he := BC.Ty.walkErase_expand_substDecl_m19 s c (T_d.ctorBinders n) τsT f hfs
            (((T_d.lifetimes.mapIdx (fun i _ => (αsT[i]?).getD none) ++ []).map
              BC.LftVar.ofOpt))
          obtain ⟨u'', hu'', he''⟩ := hu'.walkErase_m19 he.symm
          refine ⟨u'', ?_, fun A hA => ?_⟩
          · simp only [Value.expandFn, BC.Ty.expandFn]
            refine .vField hltV hwk' (.adt hT ?_) hu''
            rw [Value.fieldTypes_getElem?_nil_m637S, BC.TypeDecl.fieldTypesExists_eq_substDecl,
              List.getElem?_map, hf]
            rfl
          · obtain ⟨A', rfl⟩ := hbu A hA
            cases u'' with
            | bot B => exact ⟨B, rfl⟩
            | _ => simp [BC.Ty.walkErase_m19] at he''
  | @adt T n cn hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτk _ ih =>
      intro hg
      have hc : (Value.adt T n cn hd τs' vs ηs ζ φ).childAt (.field k) = some w := by
        simpa [Value.childAt] using hwk
      obtain ⟨u', hu', hbu⟩ := ih (hg.child hc)
      have hcons : T_d.Consistent := by
        obtain ⟨hc', -⟩ := hD.1 T_d hT.mem
        exact hc'
      rw [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hτk
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hτk
      have hfs : f.symbolicIds = ∅ :=
        BC.TypeDecl.ctor_symbolicIds_m19 hcons n f (List.mem_of_getElem? hf)
      have he := BC.Ty.walkErase_expand_substDecl_m19 s c (T_d.ctorBinders n) τsT f hfs
        (((T_d.lifetimes.mapIdx (fun i _ => (αsT[i]?).getD none) ++
          (if cn then [] else ηs.map some)).map BC.LftVar.ofOpt))
      obtain ⟨u'', hu'', he''⟩ := hu'.walkErase_m19 he.symm
      refine ⟨u'', ?_, fun A hA => ?_⟩
      · rw [Value.trProjs_cons_of_ne (Value.not_guard_of_childAt_m19 hc (by simp)) hc]
        simp only [Value.expandFn, BC.Ty.expandFn]
        refine .adt hT (by rw [List.getElem?_map, hwk]; rfl) ?_ hu''
        rw [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map, hf]
        rfl
      · obtain ⟨A', rfl⟩ := hbu A hA
        cases u'' with
        | bot B => exact ⟨B, rfl⟩
        | _ => simp [BC.Ty.walkErase_m19] at he''

/-! ### Paths and landing witnesses across the simplification -/

/-- A single folded-spine step of a node that is no guard is one of its simplification
    (round m19; both directions of `Value.foldedSpineAlong_single_of_expandFn`). -/
theorem Value.foldedSpineAlong_single_expand_iff_m19 {s : SymbolicId} {c : Bool} {v : Value}
    {e : PathElem} (hv : ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ) :
    (v.expandFn s c).FoldedSpineAlong [e] ↔ v.FoldedSpineAlong [e] := by
  cases v with
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.expandFn, Value.FoldedSpineAlong]
  | ifThenElse s' b' w τ₀ τ =>
      have hne : s ≠ s' := fun he => hv b' w τ₀ τ (by rw [he])
      simp only [Value.expandFn, if_neg hne]
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.FoldedSpineAlong]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none | some _ =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.expandFn, Value.FoldedSpineAlong]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr =>
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.expandFn, Value.FoldedSpineAlong]

/-- **Folded spines along a read path correspond across the simplification** (round m19). -/
theorem Value.foldedSpineAlong_expandFn_m19 {s : SymbolicId} {c : Bool} :
    ∀ {P : PathElems} {v y : Value}, Read v P y →
      ((v.expandFn s c).FoldedSpineAlong (Value.trProjs s v P) ↔ v.FoldedSpineAlong P)
  | [], v, y, _ => by simp [Value.trProjs, Value.FoldedSpineAlong]
  | e :: P, v, y, hr => by
      obtain ⟨w, hw, hrw⟩ := Read.cons_iff.mp hr
      by_cases hg : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard]
            simp only [Value.expandFn, ↓reduceIte, Value.FoldedSpineAlong]
            exact Value.foldedSpineAlong_expandFn_m19 hrw
        | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hw
      · have hv : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ h => hg ⟨b, u, τ_i_0, τ, h⟩
        rw [Value.trProjs_cons_of_ne hv hw,
          Value.foldedSpineAlong_cons_iff (v := v.expandFn s c) (Y := Value.trProjs s w P),
          Value.foldedSpineAlong_cons_iff (v := v) (Y := P), Value.childAt_expand s c v e hv, hw,
          Value.foldedSpineAlong_single_expand_iff_m19 hv]
        simp only [Option.map_some, Option.some.injEq, exists_eq_left']
        rw [Value.foldedSpineAlong_expandFn_m19 hrw]

/-- The translation of an appended path extends the translation of its prefix (round m19). -/
theorem Value.trProjs_append_ex_m19 (s : SymbolicId) :
    ∀ (v : Value) (A B : PathElems), ∃ B', Value.trProjs s v (A ++ B) = Value.trProjs s v A ++ B'
  | v, [], B => ⟨Value.trProjs s v B, by simp [Value.trProjs]⟩
  | v, e :: A, B => by
      cases hc : v.childAt e with
      | none =>
          refine ⟨B, ?_⟩
          by_cases hgd : (v.isGuard s && e == .ifThenElse) = true
          · simp only [List.cons_append, Value.trProjs, hc, hgd, ↓reduceIte]
          · simp only [List.cons_append, Value.trProjs, hc, hgd, Bool.false_eq_true, ↓reduceIte]
      | some w =>
          obtain ⟨B', hB'⟩ := Value.trProjs_append_ex_m19 s w A B
          refine ⟨B', ?_⟩
          by_cases hgd : (v.isGuard s && e == .ifThenElse) = true
          · simp only [List.cons_append, Value.trProjs, hc, hgd, ↓reduceIte, hB']
          · simp only [List.cons_append, Value.trProjs, hc, hgd, Bool.false_eq_true, ↓reduceIte,
              hB', List.cons_append]

/-- A read node of a value agreeing on the guards of `s` agrees on them (round m19). -/
theorem Value.GuardsAgree.read_m19 {s : SymbolicId} {c : Bool} {v w : Value} {P : PathElems}
    (h : v.GuardsAgree s c) (hr : Read v P w) : w.GuardsAgree s c :=
  fun hr' => h (hr.append hr')

/-- The translation of a path through a node that is no guard, by a child step (round m19). -/
theorem Value.trProjs_step_m19 {s : SymbolicId} {root n w : Value} {Q R : PathElems}
    {e : PathElem} (hr : Read root Q n) (hc : n.childAt e = some w)
    (hn : ∀ b u τ_i_0 τ, n ≠ .ifThenElse s b u τ_i_0 τ) :
    Value.trProjs s root (Q ++ e :: R) = Value.trProjs s root Q ++ e :: Value.trProjs s w R := by
  rw [Value.trProjs_append hr, Value.trProjs_cons_of_ne hn hc]

theorem Read.down_m19 {root m x : Value} {Q R : PathElems} (hrm : Read root Q m)
    (h : Read root (Q ++ R) x) : Read m R x := by
  obtain ⟨m', hm', hR⟩ := Read.split h
  obtain rfl := Read.det hm' hrm
  exact hR

/-- The field types at simplified arguments are the simplified field types, up to the walk image
    (round m19). -/
theorem BC.TypeDecl.fieldTypesExists_expand_m19 (hD : D.WellFormed) {T : String}
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (s : SymbolicId) (c : Bool) {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {k : Nat}
    {τ : BC.Ty} (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) :
    ∃ τ', (T_d.fieldTypesExists n αs (τs.map (BC.Ty.expandFn s c)) γs)[k]? = some τ' ∧
      τ'.walkErase_m19 = (τ.expandFn s c).walkErase_m19 := by
  have hcons : T_d.Consistent := by
    obtain ⟨hc', -⟩ := hD.1 T_d hT.mem
    exact hc'
  rw [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hk
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hk
  have hfs : f.symbolicIds = ∅ :=
    BC.TypeDecl.ctor_symbolicIds_m19 hcons n f (List.mem_of_getElem? hf)
  refine ⟨_, ?_, (BC.Ty.walkErase_expand_substDecl_m19 s c (T_d.ctorBinders n) τs f hfs _).symm⟩
  rw [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map, hf]
  rfl

/-- **A typing anchor of a value is one of its simplification**, at the translated path, up to the
    walk image of its type (round m19). -/
theorem Value.TypeAnchor.expandFn_m19 (hD : D.WellFormed) {s : SymbolicId} {c : Bool}
    {root v : Value} {Q : PathElems} {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) :
    ∃ τ', (root.expandFn s c).TypeAnchor D (Value.trProjs s root Q) (v.expandFn s c) τ' ∧
      τ'.walkErase_m19 = (τ.expandFn s c).walkErase_m19 := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hk⟩ |
      ⟨α, τ_p, β, τ_f, c', rfl, hr₀, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c', rfl, hr₀, hc, hlr, rfl⟩
  · have hc₀ := Read.cons_iff.mp (Read.down_m19 hr₀ hrQ)
    obtain ⟨w, hw, hwv⟩ := hc₀
    cases Read.det hwv (.base rfl rfl)
    have hpath := Value.trProjs_step_m19 (s := s) (R := []) hr₀ hw (fun _ _ _ _ he => by cases he)
    obtain ⟨τ', hτ', he⟩ := BC.TypeDecl.fieldTypesExists_expand_m19 hD hT s c hk
    refine ⟨τ', ⟨Value.trProjs s root Q₀,
      (Value.foldedSpineAlong_expandFn_m19 hr₀).mpr hsp, ?_, .inl ⟨k, T, n, αs, θ₀.expandFn s c,
        τs.map (BC.Ty.expandFn s c), vs.map (Value.expandFn s c), ηs, ζ, φ, T_d, ?_, ?_, hT, hτ'⟩⟩,
      he⟩
    · exact Read.expandFn hrQ
    · rw [hpath]
      simp [Value.trProjs]
    · simpa [Value.expandFn] using Read.expandFn (s := s) (c := c) hr₀
  · have hc₀ := Read.cons_iff.mp (Read.down_m19 hr₀ hrQ)
    obtain ⟨w, hw, hwv⟩ := hc₀
    cases Read.det hwv (.base rfl rfl)
    have hpath := Value.trProjs_step_m19 (s := s) (R := []) hr₀ hw (fun _ _ _ _ he => by cases he)
    refine ⟨_, ⟨Value.trProjs s root Q₀, (Value.foldedSpineAlong_expandFn_m19 hr₀).mpr hsp,
      Read.expandFn hrQ, .inr (.inl ⟨α, τ_p.expandFn s c, β, τ_f.expandFn s c,
        c'.expandFn s c, ?_, ?_, rfl⟩)⟩, ?_⟩
    · rw [hpath]
      simp [Value.trProjs]
    · simpa [Value.expandFn] using Read.expandFn (s := s) (c := c) hr₀
    · simp [BC.Ty.expandFn]
  · have hrc : Read root (Q₀ ++ [.loan]) c' := hr₀.append (Read.cons_iff.mpr ⟨c', rfl, .base rfl rfl⟩)
    have hcv := Read.cons_iff.mp (Read.down_m19 hrc (by simpa [List.append_assoc] using hrQ))
    obtain ⟨w, hw, hwv⟩ := hcv
    cases Read.det hwv (.base rfl rfl)
    have hcg := Value.not_guard_of_childAt_m19 (s := s) hw (by simp)
    have hpath : Value.trProjs s root (Q₀ ++ [.loan, .loan]) =
        Value.trProjs s root Q₀ ++ [.loan, .loan] := by
      rw [show Q₀ ++ [PathElem.loan, PathElem.loan] = Q₀ ++ .loan :: [.loan] from rfl,
        Value.trProjs_step_m19 hr₀ rfl (fun _ _ _ _ he => by cases he),
        Value.trProjs_cons_of_ne hcg hw]
      simp [Value.trProjs]
    refine ⟨_, ⟨Value.trProjs s root Q₀, (Value.foldedSpineAlong_expandFn_m19 hr₀).mpr hsp,
      Read.expandFn hrQ, .inr (.inr ⟨α, τ_p.expandFn s c, τ_c.expandFn s c, β, τ.expandFn s c,
        c'.expandFn s c, hpath, ?_, (Value.foldedSpineAlong_single_expand_iff_m19 hcg).mpr hc,
        fun h => hlr ((Value.holdsLiveRes_expandFn_m19 s c c').mp h), rfl⟩)⟩, rfl⟩
    simpa [Value.expandFn] using Read.expandFn (s := s) (c := c) hr₀

/-- **Deep below ⊥ is kept by the simplification**, at the translated path (round m19). -/
theorem Value.BelowBotD.expandFn_m19 (hD : D.WellFormed) {s : SymbolicId} {c : Bool}
    {root : Value} {P : PathElems} (h : root.BelowBotD D P) (hg : root.GuardsAgree s c) :
    (root.expandFn s c).BelowBotD D (Value.trProjs s root P) := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  have hrQ : Read root Q v := by obtain ⟨_, -, hrQ, -⟩ := hanc; exact hrQ
  obtain ⟨τ', hanc', he⟩ := hanc.expandFn_m19 (s := s) (c := c) hD
  obtain ⟨u', hu', hb⟩ := hst.expandFn_m19 hD (hg.read_m19 hrQ)
  obtain ⟨A', rfl⟩ := hb A rfl
  obtain ⟨u'', hu'', he''⟩ := hu'.walkErase_m19 he
  obtain ⟨B', hB'⟩ := Value.trProjs_append_ex_m19 s v S₁ S₂
  cases u'' with
  | bot A'' =>
      refine ⟨_, _, τ', _, B', A'', ?_, hanc', hu''⟩
      rw [List.append_assoc, Value.trProjs_append hrQ, hB', List.append_assoc]
  | _ => simp [BC.Ty.walkErase_m19] at he''

/-- Activated content is kept by the simplification, at the translated path (round m19). -/
theorem Value.InArlArbContent.expandFn_m19 {s : SymbolicId} {c : Bool} {root : Value}
    {P : PathElems} (h : root.InArlArbContent P) :
    (root.expandFn s c).InArlArbContent (Value.trProjs s root P) := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  rcases hu with ⟨α, τ_p, β, τ_f, c', rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩
  · refine ⟨Value.trProjs s root Q₀, Value.trProjs s c' R, _, ?_, Read.expandFn hru,
      .inl ⟨α, τ_p.expandFn s c, β, τ_f.expandFn s c, c'.expandFn s c, by simp [Value.expandFn]⟩⟩
    exact Value.trProjs_step_m19 hru rfl (fun _ _ _ _ he => by cases he)
  · refine ⟨Value.trProjs s root Q₀, Value.trProjs s c' R, _, ?_, Read.expandFn hru,
      .inr ⟨α, τ_p.expandFn s c, τ_c.expandFn s c, β, τ_f.expandFn s c, c'.expandFn s c,
        by simp [Value.expandFn]⟩⟩
    exact Value.trProjs_step_m19 hru rfl (fun _ _ _ _ he => by cases he)

/-- A hiding fold is kept by the simplification, at the translated path (round m19). -/
theorem Value.InsideFoldedHidingChainAlong.expandFn_m19 {E : Env} {s : SymbolicId} {c : Bool}
    {root : Value} {P : PathElems} {a : Lifetime} (h : root.InsideFoldedHidingChainAlong E P a) :
    (root.expandFn s c).InsideFoldedHidingChainAlong E (Value.trProjs s root P) a := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  have hne : ∀ b w τ_i_0 τ, Value.adt T n false αs τs υs ηs ζ φ ≠ .ifThenElse s b w τ_i_0 τ :=
    fun _ _ _ _ he => by cases he
  have hcons : ∃ R, Value.trProjs s (.adt T n false αs τs υs ηs ζ φ) (e :: S) = e :: R := by
    cases hc : (Value.adt T n false αs τs υs ηs ζ φ).childAt e with
    | none =>
        refine ⟨S, ?_⟩
        simp only [Value.trProjs, hc, Value.isGuard_false hne, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
    | some w => exact ⟨_, Value.trProjs_cons_of_ne hne hc⟩
  obtain ⟨R, hR⟩ := hcons
  refine ⟨Value.trProjs s root Q, e, R, T, n,
    (αs.map fun (αs, θ₀) => (αs, θ₀.expandFn s c)), τs.map (BC.Ty.expandFn s c),
    υs.map (Value.expandFn s c), ηs, ζ, φ, ?_, ?_, hη⟩
  · rw [Value.trProjs_append hr, hR]
  · simpa [Value.expandFn] using Read.expandFn (s := s) (c := c) hr

/-- **A landing is kept by the simplification**, at the translated path of a read subject
    (round m19). -/
theorem Value.LandedAt.expandFn_m19 (hD : D.WellFormed) {E E' : Env} {s : SymbolicId} {c : Bool}
    {root y : Value} {P : PathElems} {a : Lifetime} (h : root.LandedAt D E P a)
    (hr : Read root P y) (hg : root.GuardsAgree s c) (hC : Env.chain E a ⊆ Env.chain E' a) :
    (root.expandFn s c).LandedAt D E' (Value.trProjs s root P) a := by
  rcases h with hns | hbb | harl | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
  · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hr).mp hs)
  · exact .inr (.inl (hbb.expandFn_m19 hD hg))
  · exact .inr (.inr (.inl harl.expandFn_m19))
  · refine .inr (.inr (.inr (Value.InsideFoldedHidingChainAlong.expandFn_m19
      ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩)))
    rcases hη with hη | ⟨η, hm, hc'⟩
    · exact .inl hη
    · exact .inr ⟨η, hm, hC hc'⟩

/-- The hiding-chain disjunct is monotone in the chain (round m19). -/
theorem Value.InsideFoldedHidingChainAlong.mono_m19 {E E' : Env} {root : Value} {P : PathElems}
    {a : Lifetime} (h : root.InsideFoldedHidingChainAlong E P a)
    (hC : Env.chain E a ⊆ Env.chain E' a) : root.InsideFoldedHidingChainAlong E' P a := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := h
  refine ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩
  rcases hη with hη | ⟨η, hm, hc'⟩
  · exact .inl hη
  · exact .inr ⟨η, hm, hC hc'⟩

/-- **A promise landing is kept by the simplification**, at the translated paths (round m19). -/
theorem Value.PromiseLanded.expandFn_m19 (hD : D.WellFormed) {E E' : Env} {s : SymbolicId}
    {c : Bool} {root w y : Value} {S X : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w τ_p X a)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hrX : Read w X y)
    (hg : root.GuardsAgree s c) (hC : Env.chain E a ⊆ Env.chain E' a) :
    Value.PromiseLanded D E' (root.expandFn s c) (Value.trProjs s root S) (w.expandFn s c)
      (τ_p.expandFn s c) (Value.trProjs s w X) a := by
  have hgw : w.GuardsAgree s c :=
    hg.read_m19 (hrS.append ((Read.cons_iff (e := .deref)).mpr ⟨w, rfl, .base rfl rfl⟩))
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hifhc
  · obtain ⟨u', hu', hb⟩ := hst.expandFn_m19 hD hgw
    obtain ⟨B', rfl⟩ := hb B rfl
    obtain ⟨S₂', hS₂'⟩ := Value.trProjs_append_ex_m19 s w S₁ S₂
    exact .inl ⟨_, S₂', B', hS₂', hu'⟩
  · exact .inr (.inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hrX).mp hs))
  · exact .inr (.inr (.inl (hbb.expandFn_m19 hD hgw)))
  · exact .inr (.inr (.inr (.inl harl.expandFn_m19)))
  · refine .inr (.inr (.inr (.inr ?_)))
    have hd := (hifhc.expandFn_m19 (s := s) (c := c)).mono_m19 hC
    rwa [Value.trProjs_step_m19 hrS rfl (fun _ _ _ _ he => by cases he)] at hd

end BorrowCheck.LLBCA

end
