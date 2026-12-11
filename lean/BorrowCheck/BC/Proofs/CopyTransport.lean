/-
  BorrowCheck.BC.Proofs.CopyTransport — copyability travels backwards along
  subtyping, once it is relaxed.

  `Subtype μ τ → Copyable τ → Copyable μ` is **false**, for two reasons.

  * `Subtype-SharedBorrow-Dead-Right` puts *any* forgettable type below
    `&ᵈ α τ`, and a shared borrow is copyable; requiring every lifetime in sight
    to be frozen cannot survive `Subtype-Trans`, which does not constrain the
    intermediate type.
  * `Copyable-Adt` reads the copy clause and the type arguments of a folded ADT,
    while `Copyable-Cons` reads the fields of an unfolded one: with
    `T⟨a⟩ = C()` and the copy clause `a : Copy`, `Subtype-Adt-Struct` gives
    `T⟨Box<int>⟩ ≤ T.C⟨Box<int>⟩()`, whose target is copyable and whose source
    is not.

  `Ty.CopyableD` is copyability relaxed so that it *is* preserved by going
  down a subtyping, the lifetime conditions turned from "frozen" into the two
  facts the proof actually uses:

  * a copyable shared borrow needs `¬ LftDead Γ α`, not `α = some _` — the two
    agree on a live lifetime, and `none` is always dead;
  * a mutable loan is admitted *only* at a dead lifetime, which is how
    `Subtype-MutableLoan-Dead-Left` and `-MutableLoan-RightForget` leave one behind;

  and the ADT clauses read the *instantiated fields*, each of which only has to
  be a shared subtype of a copyable type with valid lifetimes
  (`Ty.CopyableBelow`). That predicate is closed under shared subtypes by
  `Subtype-Trans`, which is what lets the ADT rules be crossed without any
  induction on the declarations (a well-formed declaration context may contain
  structures whose fields are each other, which rules out an inductive
  unfolding).

  `Ty.CopyableD.of_copyable` goes in from `Copyable` (through the copy
  clause of the declaration, `TypeDecl.WfCopyable`), and `SubtypeM.copyableD`
  transports the relaxed predicate down any subtyping.
-/
module

public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-! ### The relaxed predicate -/

/-- `σ` is a shared subtype of a copyable type with valid lifetimes. -/
def Ty.CopyableBelow (D : DeclCtx) (Γ : LftCtx) (Δ : TyVarCtx) (σ : Ty) : Prop :=
  ∃ ρ, Copyable D Δ ρ ∧ ρ.WellFormed D Δ ∧ Ty.ValidLifetimes Γ ρ ∧
    SharedSubtype D Δ Γ σ ρ

mutual

/-- `Ty.Copyable`, relaxed so that it transports backwards along `Subtype`
    (see the module docstring). -/
def Ty.CopyableD (D : DeclCtx) (Γ : LftCtx) (Δ : TyVarCtx) : Ty → Prop
  | .lit _ => True
  | .var a => TyVarCopy Δ a
  | .tuple τs => Tys.CopyableD D Γ Δ τs
  /- The lifetime of a copyable shared borrow is a free lifetime which is not
     dead. -/
  | .shrBorrow α _ => ∃ a, α = LftVar.ofOpt a ∧ ¬ LftDead Γ a
  | .shrLoan α τ => LftVar.Closed α ∧ Ty.CopyableD D Γ Δ τ
  /- A mutable loan is never copyable, but `Subtype-MutableLoan-Dead-Left`
     lets one sit below a copyable type — always at a dead lifetime. -/
  | .mutLoan α τ => (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ a) ∧ Ty.CopyableD D Γ Δ τ
  /- Reserved loans are not copyable. The relaxed future branch accounts only
     for activation paths. -/
  | .resLoan _ _ _ β τ_f =>
      (∃ b, β = LftVar.ofOpt b ∧ LftDead Γ b) ∧ τ_f.CopyableD D Γ Δ
  | .resBorrow .. => False
  | .mutBorrow .. => False
  | .box _ => False
  /- A folded ADT: no constructor has existential lifetimes, and every instantiated
     field of every constructor is below a copyable type. -/
  | .adt T αs τs =>
      ∃ T_d αs₀, D.HasTypeDecl T T_d ∧ αs = αs₀.map LftVar.ofOpt ∧
        (∀ n, T_d.ctorExists n = []) ∧
        ∀ n, ∀ σ ∈ T_d.fieldTypes n αs₀ τs, σ.CopyableBelow D Γ Δ
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.CopyableBelow D Γ Δ
  | .bot _ => False
  | .fnPtr .. => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.CopyableD D Γ Δ ∧ τ₁.CopyableD D Γ Δ
  /- A set of variants: every field of every variant of the set is below a copyable
     type. -/
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.CopyableBelow D Γ Δ

/-- The pointwise extension of `Ty.CopyableD`. -/
def Tys.CopyableD (D : DeclCtx) (Γ : LftCtx) (Δ : TyVarCtx) : List Ty → Prop
  | [] => True
  | τ :: τs => Ty.CopyableD D Γ Δ τ ∧ Tys.CopyableD D Γ Δ τs

end

theorem Tys.CopyableD_get {D : DeclCtx} {Γ : LftCtx} {Δ : TyVarCtx} :
    ∀ {τs : List Ty}, Tys.CopyableD D Γ Δ τs →
      ∀ i (hi : i < τs.length), τs[i].CopyableD D Γ Δ := by
  intro τs
  induction τs with
  | nil => intro _ i hi; simp at hi
  | cons τ τs ih =>
      intro h i hi
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Tys.CopyableD_of_get {D : DeclCtx} {Γ : LftCtx} {Δ : TyVarCtx} :
    ∀ {τs : List Ty},
      (∀ i (hi : i < τs.length), τs[i].CopyableD D Γ Δ) →
      Tys.CopyableD D Γ Δ τs := by
  intro τs
  induction τs with
  | nil => intro _; trivial
  | cons τ τs ih =>
      intro h
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have := h (i + 1) (by simpa using hi)
      simpa only [List.getElem_cons_succ] using this

/-- A shared subtype of a type below a copyable type is below it. -/
theorem Ty.CopyableBelow.of_sharedSubtype {D : DeclCtx} {Γ : LftCtx} {Δ : TyVarCtx}
    {σ σ' : Ty} (h : SharedSubtype D Δ Γ σ σ') (h' : σ'.CopyableBelow D Γ Δ) :
    σ.CopyableBelow D Γ Δ := by
  obtain ⟨ρ, hc, hw, hv, hs⟩ := h'
  exact ⟨ρ, hc, hw, hv, SubtypeM.trans h hs⟩

/-- Every derivation is a shared one. -/
theorem SubtypeM.toSharedAny {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {σ σ' : Ty} (h : SubtypeM D Δ Γ Α m σ σ') :
    SharedSubtype D Δ Γ σ σ' := by
  have hm : m.Le .shared := by
    cases m with
    | regular => trivial
    | shared => trivial
    | fnptr => trivial
  exact (h.mode_mono hm).shared_change_alpha ∅

/-! ### Instantiating a copyable declared field -/

/-- **Copyability survives the instantiation of a declaration**, provided every
    bound lifetime of the declaration is instantiated with a nonempty lifetime
    and every type variable of the copy clause with a copyable type. -/
theorem Copyable.substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Ty}
    (hlft : ∀ α ∈ T_d.boundLifetimes, ∃ β : Lifetime, T_d.lftArg αs α = some (.free β))
    (hvar : ∀ a, TyVarCopy T_d.tyVarCtxCopy a →
      Copyable D Δ ((T_d.tyArg τs a).getD (.var a))) :
    ∀ {f : Ty}, Copyable D T_d.tyVarCtxCopy f → f.lifetimes ⊆ T_d.boundLifetimes →
      Copyable D Δ (f.substDecl T_d αs τs) := by
  intro f h
  induction h with
  | lit hv =>
      intro _
      subst hv
      simp only [Ty.substDecl]
      exact .lit rfl
  | var hv hc =>
      intro _
      subst hv
      simp only [Ty.substDecl]
      exact hvar _ hc
  | @shrBorrow _ α τ₀ hv =>
      intro hb
      subst hv
      obtain ⟨β, hβ⟩ := hlft α (hb (by simp [Ty.lifetimes, LftVar.freeLifetimes,
        LftVar.toFree?]))
      refine .shrBorrow (α := β) (τ := τ₀.substDecl T_d αs τs) ?_
      simp only [Ty.substDecl, TypeDecl.substLftVar, hβ]
  | tuple hv _ ih =>
      intro hb
      subst hv
      simp only [Ty.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (fun α hα => hb (by
        simp only [Ty.lifetimes]
        exact Tys.mem_foldl_lifetimes (List.getElem_mem _) hα))
  | @shrLoan _ α₀ _ hv _ ih =>
      intro hb
      subst hv
      have hin := ih (fun α hα => hb (by
        simp only [Ty.lifetimes, Finset.mem_union]
        exact Or.inr hα))
      simp only [Ty.substDecl]
      cases α₀ with
      | none => exact .shrLoan (α := none) rfl hin
      | some a =>
          obtain ⟨β, hβ⟩ := hlft a (hb (by
            simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]))
          refine .shrLoan (α := some β) ?_ hin
          simp [TypeDecl.substLftVar, hβ]
  | symbolic hv =>
      intro _
      subst hv
      simp only [Ty.substDecl]
      exact .symbolic rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hb
      subst hv
      simp only [Ty.substDecl]
      exact .ifThenElse rfl
        (ih₀ (fun α hα => hb (by
          simp only [Ty.lifetimes]
          exact Finset.mem_union_left _ hα)))
        (ih₁ (fun α hα => hb (by
          simp only [Ty.lifetimes]
          exact Finset.mem_union_right _ hα)))
  | fnPtr hv =>
      intro _
      subst hv
      simp only [Ty.substDecl]
      exact .fnPtr rfl
  | @adt _ U _ _ βs ρs hv hd hC hlen _ ih =>
      intro hb
      subst hv
      have hβs : ∀ β ∈ βs, ∃ β', T_d.lftArg αs β = some (.free β') := fun β hβ =>
        hlft β (hb (by
          simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
            List.mem_map]
          exact Or.inl ⟨_, ⟨_, ⟨β, hβ, rfl⟩, rfl⟩, by simp [LftVar.ofOpt, LftVar.toFree?]⟩))
      refine .adt (αs := βs.map (fun β => (LftVar.toFree? (T_d.lftArg αs β)).getD β))
        (τs := ρs.map (Ty.substDecl T_d αs τs)) ?_ hd hC (by simpa using hlen)
        (fun j hj hcj => ?_)
      · simp only [Ty.substDecl, List.map_map]
        congr 1
        refine List.map_congr_left (fun β hβ => ?_)
        obtain ⟨β', hβ'⟩ := hβs β hβ
        simp [LftVar.ofOpt, TypeDecl.substLftVar, hβ', LftVar.toFree?]
      · simp only [List.getElem_map]
        exact ih j (by simpa using hj) hcj (fun α hα => hb (by
          simp only [Ty.lifetimes, Finset.mem_union]
          exact Or.inr (Tys.mem_foldl_lifetimes (List.getElem_mem _) hα)))
  | cons hv _ ih =>
      intro hb
      subst hv
      simp only [Ty.substDecl]
      refine .cons rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk) (fun α hα => hb (by
        simp only [Ty.lifetimes]
        exact Tys.mem_foldl_lifetimes (List.getElem_mem _) hα))
  | variants hv _ ih =>
      intro hb
      subst hv
      rw [Ty.substDecl_variants]
      refine .variants rfl fun n υs h k hk => ?_
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      rw [List.getElem_map]
      exact ih n υs₀ h₀ k hk (fun α hα => hb (Ty.mem_lifetimes_variants.mpr
        ⟨υs₀, Variants.lookup_mem h₀, _, List.getElem_mem hk, hα⟩))

/-- No constructor of a declaration with a copy clause has existential lifetimes
    (`TypeDecl.WfCopyable`). -/
theorem TypeDecl.ctorExists_nil_of_copy {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {C : List Bool} (hd : D.HasTypeDecl T T_d) (hC : T_d.copy = some C)
    (n : Nat) : T_d.ctorExists n = [] := by
  by_cases hn : n < T_d.constructors.length
  · exact ((hD.typeDecl hd).2.2.2.2.1 C hC n hn).1
  · simp [TypeDecl.ctorExists, TypeDecl.ctor,
      List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega)]

/-- **The instantiated fields of a copyable folded ADT are copyable**: they are
    copyable in the declaration's context extended by its copy clause
    (`TypeDecl.WfCopyable`), and the arguments the clause selects are
    copyable. -/
theorem Copyable.fieldTypes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {C : List Bool} {αs : List Lifetime} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hC : T_d.copy = some C)
    (hlenα : T_d.lifetimes.length = αs.length) (hlenτ : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < τs.length), C[j]? = some true → Copyable D Δ τs[j])
    (n : Nat) {σ : Ty} (hσ : σ ∈ T_d.fieldTypes n (αs.map some) τs) :
    Copyable D Δ σ := by
  have hwfT := hD.typeDecl hd
  rw [TypeDecl.fieldTypes_eq_substDecl] at hσ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hσ
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hcopy : Copyable D T_d.tyVarCtxCopy f := hwfT.2.2.2.2.1.types hC hctor hf
  -- a copyable declaration has no existential lifetime
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Constructor.types] at hf
  have hex : (T_d.ctor n).exists = [] := (hwfT.2.2.2.2.1 C hC n hn).1
  have hbound : f.lifetimes ⊆ T_d.boundLifetimes := fun x hx => by
    simpa [hex] using (hwfT.1.1 _ hctor f hf).1 hx
  refine Copyable.substDecl (fun α hα => ?_) (fun a ha => ?_) hcopy hbound
  · have hmem := TypeDecl.lftArg_mem (αs := (αs.map some).map LftVar.ofOpt) hα
      (by simpa using hlenα)
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hmem
    obtain ⟨β, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨β, by rw [← he]; rfl⟩
  · simp only [TyVarCopy, TypeDecl.tyVarCtxCopy, TypeDecl.tyVarCtx, Set.mem_union,
      Set.mem_ofPred_eq] at ha
    rcases ha with ⟨_, _, _, heq⟩ | ⟨i, hi, C', hC', hCi, heq⟩
    · injection heq with _ hc
      simp at hc
    · injection heq with hname _
      subst hname
      rw [hC] at hC'
      injection hC' with hCC
      subst hCC
      have hiτ : i < τs.length := by omega
      rw [TypeDecl.tyArg_getElem hwfT.1.2.2.2.2.2.1 hi, List.getElem?_eq_getElem hiτ,
        Option.getD_some]
      exact hargs i hiτ hCi

/-! ### Going in -/

/-- **Going in**: a copyable, well-formed type whose lifetimes are valid is
    relaxed-copyable. -/
theorem Ty.CopyableD.of_copyable {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Δ : TyVarCtx} :
    ∀ {τ : Ty}, Copyable D Δ τ → τ.WellFormed D Δ → Ty.ValidLifetimes Γ τ →
      τ.CopyableD D Γ Δ := by
  intro τ h
  induction h with
  | lit hv => intro _ _; subst hv; trivial
  | var hv hc => intro _ _; subst hv; exact hc
  | @shrBorrow _ α _ hv =>
      intro _ hval
      subst hv
      have hlive : LftLive Γ α := by
        rw [Ty.ValidLifetimes_shrBorrow] at hval
        simpa using hval.1
      exact ⟨some α, rfl, fun hdead => hdead.not_live hlive⟩
  | tuple hv _ ih =>
      intro hw hval
      subst hv
      simp only [Ty.CopyableD]
      rw [Ty.WellFormed.tuple_iff] at hw
      rw [Ty.ValidLifetimes_tuple] at hval
      exact Tys.CopyableD_of_get (fun i hi =>
        ih i hi (hw _ (List.getElem_mem hi)) (hval _ (List.getElem_mem hi)))
  | shrLoan hv _ ih =>
      intro hw hval
      subst hv
      simp only [Ty.CopyableD]
      rw [Ty.WellFormed.shrLoan_iff] at hw
      rw [Ty.ValidLifetimes_shrLoan] at hval
      exact ⟨hw.2, ih hw.1 hval.2⟩
  | symbolic hv => intro _ _; subst hv; trivial
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hw hval
      subst hv
      simp only [Ty.CopyableD]
      rw [Ty.WellFormed.ifThenElse_iff] at hw
      rw [Ty.ValidLifetimes_ifThenElse] at hval
      exact ⟨ih₀ hw.2.1 hval.1, ih₁ hw.2.2 hval.2⟩
  | fnPtr hv => intro _ _; subst hv; trivial
  | @adt _ T T_d C αs τs hv hd hC hlen hargs _ =>
      intro hw hval
      subst hv
      simp only [Ty.CopyableD]
      obtain ⟨⟨T_d', hd', hlα, -⟩, hwτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      rw [Ty.ValidLifetimes_adt] at hval
      have hαs : ∀ α ∈ αs.map some, LftValid Γ α := by
        intro α hα
        exact LftValidV_ofOpt.mp (hval.1 _ (List.mem_map_of_mem hα))
      refine ⟨T_d, αs.map some, hd, rfl, TypeDecl.ctorExists_nil_of_copy hD hd hC,
        fun n σ hσ => ⟨σ, ?_, ?_, ?_, .refl⟩⟩
      · exact Copyable.fieldTypes hD hd hC (by simpa using hlα) hlen hargs n hσ
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hσ
        exact TypeDecl.fieldTypes_wellFormed hD hd (by simpa [List.map_map] using hw) k hk
      · exact TypeDecl.fieldTypes_allLive hαs hval.2 n hσ
  | cons hv hfields _ =>
      intro hw hval
      subst hv
      simp only [Ty.CopyableD]
      intro υ hυ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact ⟨_, hfields k hk, (Ty.WellFormed.cons_iff.mp hw).2.2 _ hυ,
        Ty.ValidLifetimes_cons.mp hval _ hυ, .refl⟩
  | variants hv hfields _ =>
      intro hw hval
      subst hv
      simp only [Ty.CopyableD]
      intro υs hυs υ hυ
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact ⟨_, hfields n υs hn k hk, hw.variants_inv.2 n υs hn k hk,
        Ty.ValidLifetimes_variants.mp hval υs hυs _ hυ, .refl⟩

/-- A type below a copyable type, if well formed, is relaxed-copyable (once the
    backward transport `SubtypeM.copyableD` is available, see below). -/
theorem Ty.CopyableBelow.copyable {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Δ : TyVarCtx} {σ : Ty} (h : σ.CopyableBelow D Γ Δ) :
    ∃ ρ, ρ.CopyableD D Γ Δ ∧ SharedSubtype D Δ Γ σ ρ := by
  obtain ⟨ρ, hc, hw, hv, hs⟩ := h
  exact ⟨ρ, Ty.CopyableD.of_copyable hD hc hw hv, hs⟩

/-! ### The backward transport

The point of the relaxation: `Ty.CopyableD` *is* preserved by going down a
subtyping, so `Subtype-Trans` is a plain composition. The rules that defeat
`Copyable` become harmless instead: `Subtype-SharedBorrow-Dead-Right` because the
target's clause says its lifetime is not dead, `Subtype-Bot` (with
`-MutableBorrow`, `-Box`) because the target's clause is `False`, and the ADT
rules because the fields of the source are shared subtypes of those of the
target (`TypeDecl.fieldTypes_sharedSubtype`), and `Ty.CopyableBelow` is
closed under shared subtypes.

`Subtype-MutableLoan-RightForget` is the only rule whose premise sits at `Γ.kill α`;
its target's clause supplies `LftDead Γ α`, hence `Γ.kill α = Γ`. -/

/-- The mode of an ADT argument is below its mode under a shared borrow. -/
private theorem TypeDecl.adtMode_le_shared (T_d : TypeDecl) (j : Nat) (m : SubtypeMode) :
    (T_d.adtMode j m).Le (T_d.adtMode j .shared) := by
  unfold TypeDecl.adtMode
  split
  · trivial
  · cases m with
    | regular => trivial
    | shared => trivial
    | fnptr => trivial

/-- The constructors of a structure other than the first have no field. -/
private theorem TypeDecl.fieldTypes_of_length_le {T_d : TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n) (αs : List (Option Lifetime)) (τs : List Ty) :
    T_d.fieldTypes n αs τs = [] := by
  simp [TypeDecl.fieldTypes_eq_substDecl, TypeDecl.ctor, List.getElem?_eq_none hn, Constructor.types]

set_option maxHeartbeats 1000000 in
/-- **Relaxed copyability is preserved by going down a subtyping.** -/
theorem SubtypeM.copyableD {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {m : SubtypeMode} {μ τ : Ty} (h : SubtypeM D Δ Γ Α m μ τ) :
    μ.WellFormed D Δ → τ.CopyableD D Γ Δ → μ.CopyableD D Γ Δ := by
  refine SubtypeM.recAll (t := h)
    (motive_1 := fun Γ₀ _ _ μ τ _ =>
      μ.WellFormed D Δ → τ.CopyableD D Γ₀ Δ → μ.CopyableD D Γ₀ Δ)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box
    ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons
    ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
        ?variantsCons ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot
    ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.ifThenElse_iff] at hw
      exact ⟨ih₀ hw.2.1 hc.1, ih₁ hw.2.2 hc.2⟩
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ _ ihc ihf hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.resLoan_iff] at hw
      obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩, ihf hw.2.2.2.2.1 hcf⟩
  case resBorrow | resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      simp only [Ty.CopyableD] at *
  case resLoanActivate =>
      intros
      subst_vars
      rename_i hc
      exact hc
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hd _ _ _ hc
      subst he₀; subst he₁
      exact hc
  case fSubtype => intros; trivial
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case refl =>
      intros
      rename_i he₀ _ hc
      subst he₀
      exact hc
  case transRule =>
      intros
      rename_i h₀ _ ih₀ ih₁ hw hc
      exact ih₀ hw (ih₁ (h₀.wf_fwd hD hw) hc)
  /- Every rule whose *target* is a mutable borrow, a box or a bottom is
     vacuous: those heads are not relaxed-copyable. -/
  case mutBorrow | box | bot | sharedBot | mutBorrowDeadRight | sharedMutBorrowDeadRight =>
      intros
      subst_vars
      simp only [Ty.CopyableD] at *
  /- A shared borrow at a dead lifetime is not relaxed-copyable either. -/
  case shrBorrowDeadRight =>
      intros
      rename_i he₀ he₁ _ hdead _ _ _ _ hc
      subst he₀; subst he₁
      simp only [Ty.CopyableD] at hc
      obtain ⟨b, hb, hnd⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact absurd hdead hnd
  case sharedShrBorrowDeadRight =>
      intros
      rename_i _ he₀ he₁ hdead _ _ hc
      subst he₀; subst he₁
      simp only [Ty.CopyableD] at hc
      obtain ⟨b, hb, hnd⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact absurd hdead hnd
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hlft _ _ _ hc
      subst he₀; subst he₁
      simp only [Ty.CopyableD] at hc ⊢
      obtain ⟨b, hb, hnd⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨_, LftVar.monadLift_eq_ofOpt _, fun hdead => hnd (.leDead hdead hlft)⟩
  case mutLoan =>
      intros
      rename_i he₀ he₁ hlft _ ih hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.mutLoan_iff] at hw
      obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hlft⟩, ih hw.1 hcτ⟩
  case shrLoan =>
      intros
      rename_i he₀ he₁ _ _ ih hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.shrLoan_iff] at hw
      exact ⟨LftVar.closedIn_bind_free [] _, ih hw.1 hc.2⟩
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is dropped
         and relaxed copyability of the inner type is all that is needed. -/
      intros
      rename_i he₀ he₁ _ _ _ _ ih hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.shrLoan_iff] at hw
      exact ⟨LftVar.closedIn_bind_free [] _, ih hw.1 hc⟩
  case tuple =>
      intros
      rename_i he₀ he₁ hlen _ ih hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.tuple_iff] at hw
      refine Tys.CopyableD_of_get (fun i hi => ?_)
      exact ih i hi (hw _ (List.getElem_mem hi)) (Tys.CopyableD_get hc i (by omega))
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ _ hdead _ ih hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.mutLoan_iff] at hw
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hdead⟩, ih hw.1 hc⟩
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ _ _ _ ih hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.shrLoan_iff] at hw
      exact ⟨LftVar.closedIn_bind_free [] _, ih hw.1 hc⟩
  case mutLoanRightForget =>
      intros
      subst_vars
      rename_i ih _ hw hc
      obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      rw [LftCtx.kill_eq_of_dead hd] at ih
      exact ih hw hcτ
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ _ ih hw hc
      subst he₀; subst he₁
      exact ih hw hc.2
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih hw hc
      subst he₀; subst he₁
      exact ih hw hc.2
  case adt =>
      intro Γ₀ _ m₀ _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hw hc
      subst he₀; subst he₁
      obtain ⟨T_d', αs₀, hd', hαs, hex, hfields⟩ := hc
      obtain rfl := hd.unique hd'
      obtain rfl : αs' = αs₀ := List.map_injective_iff.mpr
        (fun _ _ h => LftVar.ofOpt_inj.mp h) hαs
      have hw' := (SubtypeM.adtOld rfl rfl hd hlenα hα hlenτ hτ :
        SubtypeM D Δ Γ₀ ∅ m₀ _ _).wf_fwd hD hw
      obtain ⟨⟨T_d₀, hd₀, -, hnt₀⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd₀
      obtain ⟨⟨T_d₁, hd₁, -, hnt₁⟩, hargs', -⟩ := Ty.WellFormed.adt_iff.mp hw'
      obtain rfl := hd.unique hd₁
      have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
        refine List.ext_getElem (by simp [hlenτ]) (fun j hj hj' => ?_)
        simp only [List.getElem_map]
        exact (hτ j (by simpa using hj)).toShape
      have hok : SubstWfOk D T_d Δ τs τs' :=
        ⟨hD, hnt₀, hnt₁, fun v hv => (hargs v hv).toL, fun v hv => (hargs' v hv).toL, hshape,
          fun v hv => Ty.WellFormed.closed v (hargs v hv),
          fun v hv => Ty.WellFormed.closed v (hargs' v hv)⟩
      refine ⟨T_d, αs, hd, rfl, hex, fun n σ hσ => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hσ
      have hsub := TypeDecl.fieldTypes_sharedSubtype (n := n) (hD.consistent hd)
        (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hok hlenα hα hlenτ
        (fun j hj => (hτ j hj).mode_mono (T_d.adtMode_le_shared j m₀)) hargs hargs' k hk
      exact Ty.CopyableBelow.of_sharedSubtype hsub (hfields n _ (List.getElem_mem _))
  case cons =>
      intro Γ₀ _ _ _ _ T n τs τs' υs υs' he₀ he₁ hlenτ _ hlenυ hυ _ _ hc
      subst he₀; subst he₁
      simp only [Ty.CopyableD] at hc ⊢
      intro υ hmem
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      exact Ty.CopyableBelow.of_sharedSubtype (hυ k hk).toSharedAny
        (hc _ (List.getElem_mem (by omega)))
  case consAdt =>
      intro Γ₀ _ _ _ _ T T_d n αs' τs τs' υs τf he₀ he₁ hd _ _ _ _ hτf hlenυ hυ _ _ _ _ hc
      subst he₀; subst he₁
      obtain ⟨T_d', αs₀, hd', hαs, -, hfields⟩ := hc
      obtain rfl := hd.unique hd'
      obtain rfl : αs' = αs₀ := List.map_injective_iff.mpr
        (fun _ _ h => LftVar.ofOpt_inj.mp h) hαs
      subst hτf
      simp only [Ty.CopyableD]
      intro υ hmem
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      exact Ty.CopyableBelow.of_sharedSubtype (hυ k hk).toSharedAny
        (hfields n _ (List.getElem_mem (by omega)))
  case adtStruct =>
      intro Γ₀ _ _ _ _ T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf hlenυ hυ _ _ hex _ hc
      subst he₀; subst he₁
      simp only [Ty.CopyableD] at hc
      refine ⟨T_d, αs, hd, rfl, fun n => ?_, fun n σ hσ => ?_⟩
      · cases n with
        | zero => exact hex
        | succ n =>
            simp [TypeDecl.ctorExists, TypeDecl.ctor,
              List.getElem?_eq_none (show T_d.constructors.length ≤ n + 1 by omega)]
      cases n with
      | zero =>
          rw [hτf] at hσ
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hσ
          exact Ty.CopyableBelow.of_sharedSubtype (hυ k hk).toSharedAny
            (hc _ (List.getElem_mem (by omega)))
      | succ n =>
          rw [TypeDecl.fieldTypes_of_length_le (by omega)] at hσ
          simp at hσ
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ hv₁
      intros
      obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
      trivial
  case covariant | contravariant | invariant
  | fVar | fBox | fTuple | fLit | fMutBorrow
  | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial
  case sharedResLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihc ihf hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.resLoan_iff] at hw
      obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩, ihf hw.2.2.2.2.1 hcf⟩
  case sharedResLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ hc
      subst he₀; subst he₁
      exact hc
  case variants =>
      intro Γ₀ _ _ _ _ T T_d τs τs' V V' σ he₀ he₁ _ _ _ _ _ _ hnone hlenυ hυ _ _ _ _ _ hc
      subst he₀ he₁
      simp only [Ty.CopyableD] at hc ⊢
      intro υs hυs υ hmem
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hnone n (by simp [hn]))
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      have hlen := hlenυ n υs υs' ⟨hn, hn'⟩
      exact Ty.CopyableBelow.of_sharedSubtype (hυ n υs υs' ⟨hn, hn'⟩ k hk (hlen ▸ hk)).toSharedAny
        (hc υs' (Variants.lookup_mem hn') _ (List.getElem_mem (hlen ▸ hk)))
  case consVariants =>
      intro Γ₀ _ _ _ _ T T_d n τs υs V he₀ he₁ _ _ hn _ _ hc
      subst he₀ he₁
      simp only [Ty.CopyableD] at hc ⊢
      exact hc υs (Variants.lookup_mem hn)
  case variantsCons =>
      intro Γ₀ _ _ _ _ T T_d n τs τs' υs υs' V he₀ he₁ _ _ _ _ hn hnone hlenυ hυ _ _ hc
      subst he₀ he₁
      simp only [Ty.CopyableD] at hc ⊢
      intro υs₀ hυs₀ υ hmem
      obtain ⟨n', hn'⟩ := Variants.exists_lookup_of_mem hυs₀
      obtain ⟨-, rfl⟩ := Variants.eq_of_lookup_singleton hn hnone hn'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      exact Ty.CopyableBelow.of_sharedSubtype (hυ k hk).toSharedAny
        (hc _ (List.getElem_mem (by omega)))
  case variantsAdt =>
      intro Γ₀ _ _ _ _ T T_d αs' τs τs' V σ he₀ he₁ hd _ _ _ _ _ _ hσ hlen hυ _ _ hc
      subst he₀ he₁ hσ
      obtain ⟨T_d', αs₀, hd', hαs, hfields⟩ := hc
      obtain rfl := hd.unique hd'
      obtain rfl : αs' = αs₀ := List.map_injective_iff.mpr
        (fun _ _ h => LftVar.ofOpt_inj.mp h) hαs
      simp only [Ty.CopyableD]
      intro υs hυs υ hmem
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      have hk' : k < (T_d.ctor n).fields.length := hlen n υs hn ▸ hk
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hs := (hυ n υs hn k hk hk').toSharedAny
      rw [← TypeDecl.getElem_fieldTypes hkf hk'] at hs
      exact Ty.CopyableBelow.of_sharedSubtype hs (hfields.2 n _ (List.getElem_mem hkf))
  case fVariants => intros; trivial
  case sharedShrLoanLeft =>
      intros
      rename_i he₀ he₁ _ ih hw hc
      subst he₀; subst he₁
      rw [Ty.WellFormed.shrLoan_iff] at hw
      exact ⟨LftVar.closedIn_bind_free [] _, ih hw.1 hc⟩
  case sharedMutLoanRight =>
      /- The only shared rule whose premise sits at `Γ.kill α`; the target's
         clause supplies `LftDead Γ α`, hence `Γ.kill α = Γ`. -/
      intros
      rename_i he₀ he₁ _ ih hw hc
      subst he₀; subst he₁
      obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      rw [LftCtx.kill_eq_of_dead hd] at ih
      exact ih hw hcτ

/-- **Relaxed copyability is preserved by going down a subtyping.** -/
theorem Subtype.copyableD {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {μ τ : Ty} (h : Subtype D Δ Γ Α μ τ) :
    μ.WellFormed D Δ → τ.CopyableD D Γ Δ → μ.CopyableD D Γ Δ :=
  SubtypeM.copyableD hD h

/-- **Relaxed copyability is preserved by going down a *shared* subtyping.** -/
theorem SharedSubtype.copyableD {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {μ τ : Ty} (h : SharedSubtype D Δ Γ μ τ) :
    μ.WellFormed D Δ → τ.CopyableD D Γ Δ → μ.CopyableD D Γ Δ :=
  SubtypeM.copyableD hD h

/-- **A well-formed type below a copyable type is relaxed-copyable.** -/
theorem Ty.CopyableBelow.copyableD {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Δ : TyVarCtx} {σ : Ty} (h : σ.CopyableBelow D Γ Δ) (hw : σ.WellFormed D Δ) :
    σ.CopyableD D Γ Δ := by
  obtain ⟨ρ, hρ, hs⟩ := h.copyable hD
  exact hs.copyableD hD hw hρ

end BorrowCheck.BC

end
