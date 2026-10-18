/-
  BorrowCheck.BC.Proofs.Ghost.DeadRename — L2 (dead renaming) on the callable
  fragment.

  A map `g` on optional lifetimes which only moves lifetimes dead in `Γ` (`∅`
  included) to lifetimes dead in `Γ` (`LftDeadMove Γ g`) does not change a
  callable type up to subtyping: `τ` and `g(τ)` are subtypes of each other in
  `Γ`, for both subtyping judgements (`Subtype` at every index `Α`, and
  `SharedSubtype`) (`Value.CallFrag.deadMove`, `Value.CallableAt.deadMove`).

  Instances: `{∅ ↦ γ}` (`LftDeadMove.substEmpty`), the collapse map
  `α? ↦ if Γ ⊢ dead(α?) then γ else α?` (`LftDeadMove.collapse`) and
  `end_Γ` (`LftDeadMove.endLft`), for `γ` dead in `Γ` — in the ghost route, `Γ`
  is the typing context `Γ♭`, where the ghost `γ` is dead.

  The proof is by induction on the *callable fragment* `Value.CallFrag`, which
  only records the shape of a callable type (`Value.CallableAt.callFrag`) and is
  closed under the instantiation of declarations at arbitrary optional lifetimes
  (`Value.CallFrag.substDecl`). The
  function-pointer case needs no re-choice of the opening lifetimes: the
  constructed `Subtype-FnPtr` derivation opens the binder at lifetimes fresh for
  the lifetimes moved by `g` as well, which `g` therefore fixes, and the
  constraints opened in `Γ ∪ {β⃗, open(β⃗, C)}` and in
  `Γ ∪ {β⃗, open(β⃗, g(C))}` entail each other (`LftDeadMove.satisfiesList_iff`:
  an endpoint moved by `g` is dead, and a dead longer endpoint kills the
  shorter one on opening).
-/
module

public import BorrowCheck.BC.Proofs.Ghost.FnPtrInst
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.VarianceFnPtr
public import BorrowCheck.BC.Proofs.DeepTF.SubstDeclTrans

@[expose] public section

namespace BorrowCheck.BC

/-! ### Dead renamings -/

/-- `g` only moves lifetimes dead in `Γ` (`∅` included) to lifetimes dead in
    `Γ`. Proof-only. -/
def LftDeadMove (Γ : LftCtx) (g : Option Lifetime → Option Lifetime) : Prop :=
  ∀ a, g a ≠ a → LftDead Γ a ∧ LftDead Γ (g a)

/-- A dead move whose moved lifetimes, and their images, lie in the finite set
    `X`. Proof-only. -/
structure LftDeadMap (Γ : LftCtx) (g : Option Lifetime → Option Lifetime)
    (X : Finset Lifetime) : Prop where
  move : LftDeadMove Γ g
  supp : ∀ a, g a ≠ a → ∀ x, a = some x → x ∈ X
  img : ∀ a, g a ≠ a → ∀ x, g a = some x → x ∈ X

namespace LftDeadMove

variable {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}

theorem fix (h : LftDeadMove Γ g) {a : Option Lifetime} (ha : ¬ LftDead Γ a) : g a = a :=
  Classical.byContradiction fun hne => ha (h a hne).1

theorem dead (h : LftDeadMove Γ g) {a : Option Lifetime} (ha : LftDead Γ a) :
    LftDead Γ (g a) := by
  by_cases hga : g a = a
  · rw [hga]; exact ha
  · exact (h a hga).2

/-- A moved lifetime and its image are equal in `Γ` (both are dead). -/
theorem ge (h : LftDeadMove Γ g) (a : Option Lifetime) :
    LftLe Γ (g a) a ∧ LftLe Γ a (g a) := by
  by_cases ha : g a = a
  · rw [ha]; exact ⟨.refl rfl, .refl rfl⟩
  · exact ⟨.deadLe (h a ha).2, .deadLe (h a ha).1⟩

/-- `lifetime_comp` holds between a lifetime and its image, in both directions,
    at every variance. -/
theorem lftComp (h : LftDeadMove Γ g) (v : Variance) (a : Option Lifetime) :
    LftComp Γ v a (g a) ∧ LftComp Γ v (g a) a := by
  obtain ⟨h₁, h₂⟩ := h.ge a
  cases v with
  | covariant => exact ⟨h₁, h₂⟩
  | contravariant => exact ⟨h₂, h₁⟩
  | invariant => exact ⟨⟨h₂, h₁⟩, ⟨h₁, h₂⟩⟩

/-- A dead move reflects and preserves the orderings of `Γ`. -/
theorem lftLe_iff (h : LftDeadMove Γ g) {a b : Option Lifetime} :
    LftLe Γ (g a) (g b) ↔ LftLe Γ a b := by
  constructor
  · intro hle
    by_cases hd : LftDead Γ a
    · exact .deadLe hd
    · rw [h.fix hd] at hle
      by_cases hb : g b = b
      · rwa [hb] at hle
      · exact absurd (LftDead.leDead (h b hb).2 hle) hd
  · intro hle
    by_cases hd : LftDead Γ a
    · exact .deadLe (h.dead hd)
    · rw [h.fix hd]
      by_cases hb : g b = b
      · rwa [hb]
      · exact absurd (LftDead.leDead (h b hb).1 hle) hd

/-- `Γ ⊢ g(C)` iff `Γ ⊢ C`. -/
theorem satisfiesList_iff (h : LftDeadMove Γ g) (C : List LftOptConstraint) :
    Γ.SatisfiesList (C.map fun c => ⟨g c.shorter, g c.longer⟩) ↔ Γ.SatisfiesList C := by
  simp only [LftCtx.SatisfiesList, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun _ _ => h.lftLe_iff

/-- Dead moves compose. -/
theorem comp {g₁ g₂ : Option Lifetime → Option Lifetime} (h₁ : LftDeadMove Γ g₁)
    (h₂ : LftDeadMove Γ g₂) : LftDeadMove Γ (g₂ ∘ g₁) := by
  intro a ha
  by_cases h₁a : g₁ a = a
  · have h₂a : g₂ a ≠ a := by simpa [Function.comp_apply, h₁a] using ha
    simp only [Function.comp_apply, h₁a]
    exact h₂ a h₂a
  · exact ⟨(h₁ a h₁a).1, h₂.dead (h₁ a h₁a).2⟩

/-- `{∅ ↦ γ}` is a dead move when `γ` is dead. -/
theorem substEmpty {γ : Lifetime} (hγ : LftDead Γ (some γ)) :
    LftDeadMove Γ (fun a => some (a.getD γ)) := by
  intro a ha
  rcases a with _ | x
  · exact ⟨.empty, hγ⟩
  · exact absurd rfl ha

open Classical in
/-- The collapse map `α? ↦ if Γ ⊢ dead(α?) then γ else α?` (every dead lifetime,
    `∅` included, replaced by `γ`) is a dead move when `γ` is dead. -/
theorem collapse {γ : Lifetime} (hγ : LftDead Γ (some γ)) :
    LftDeadMove Γ (fun a => if LftDead Γ a then some γ else a) := by
  intro a ha
  by_cases hd : LftDead Γ a
  · show LftDead Γ a ∧ LftDead Γ (if LftDead Γ a then some γ else a)
    rw [if_pos hd]
    exact ⟨hd, hγ⟩
  · simp only [hd, if_false, ne_eq, not_true_eq_false] at ha

/-- `end_Γ` is a dead move. -/
theorem endLft : LftDeadMove Γ Γ.endLft := by
  intro a ha
  by_cases hd : LftDead Γ a
  · simp only [LftCtx.endLft]
    rw [if_pos hd]
    exact ⟨hd, .empty⟩
  · simp only [LftCtx.endLft, hd, if_false, ne_eq, not_true_eq_false] at ha

end LftDeadMove

/-- A lifetime dead in `Γ` and not opened stays dead in `Γ ∪ {β⃗, C}`. -/
theorem LftDead.extend_of_not_mem {Γ : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    {a : Option Lifetime} (hd : LftDead Γ a) (hβ : ∀ x, a = some x → x ∉ βs) :
    LftDead (Γ.extend βs C) a := by
  cases hd with
  | mem hn =>
      refine .mem fun hl => ?_
      rw [LftCtx.extend_eq_killSet] at hl
      simp only [LftCtx.killSet, Finset.mem_filter] at hl
      rcases LftCtx.mem_extendPre_live.mp hl.1 with h | h
      · exact hn h
      · exact hβ _ rfl h
  | empty => exact .empty

/-- A dead map stays a dead map when a binder is opened at lifetimes avoiding its
    support. -/
theorem LftDeadMap.extend {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    {X : Finset Lifetime} (h : LftDeadMap Γ g X) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ X) (C : List LftOptConstraint) :
    LftDeadMap (Γ.extend βs C) g X := by
  refine ⟨fun a ha => ⟨?_, ?_⟩, h.supp, h.img⟩
  · exact LftDead.extend_of_not_mem (h.move a ha).1 fun x hx hxβ => hβ x hxβ (h.supp a ha x hx)
  · exact LftDead.extend_of_not_mem (h.move a ha).2 fun x hx hxβ => hβ x hxβ (h.img a ha x hx)

/-! ### Opening the mapped constraints -/

/-- Mapping an optional free lifetime of a type. -/
theorem LftVar.mapFree_coe (g : Option Lifetime → Option Lifetime) (a : Option Lifetime) :
    LftVar.mapFree g (a : Option LftVar) = ((g a : Option Lifetime) : Option LftVar) := by
  have hc : ∀ b : Option Lifetime, (b : Option LftVar) = LftVar.ofOpt b := by
    intro b; rcases b with _ | b <;> rfl
  rw [hc, hc, LftVar.mapFree_ofOpt]

theorem LftVar.toFree?_mapFree_of_closed (g : Option Lifetime → Option Lifetime)
    {x : Option LftVar} (hx : LftVar.ClosedIn [] x) :
    LftVar.toFree? (LftVar.mapFree g x) = g (LftVar.toFree? x) := by
  have hof : ∀ b : Option Lifetime, LftVar.toFree? (LftVar.ofOpt b) = b := by
    intro b; rcases b with _ | b <;> rfl
  rcases x with _ | ⟨α⟩ | ⟨d, i⟩
  · exact hof _
  · exact hof _
  · simp [LftVar.ClosedIn] at hx

/-- Opening the constraints mapped by `g`, at lifetimes fixed by `g`, is mapping
    the opened constraints, when these are closed. -/
theorem LftVarConstraint.openFree_mapFree {βs : List Lifetime}
    (g : Option Lifetime → Option Lifetime) (hg : (βs.map some).map g = βs.map some)
    {C : List LftVarConstraint}
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C)) :
    LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C) =
      (LftVarConstraint.openFree (βs.map some) C).map
        fun c => ⟨g c.shorter, g c.longer⟩ := by
  unfold LftVarConstraint.openFree
  rw [← LftVarConstraint.mapFree_openBody g hg C]
  simp only [LftVarConstraint.mapFree, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨hs, hl⟩ := hC c hc
  simp only [Function.comp_apply, LftVarConstraint.toFree,
    LftVar.toFree?_mapFree_of_closed g hs, LftVar.toFree?_mapFree_of_closed g hl]

/-! ### The callable fragment -/

/-- The *callable fragment*: the shapes of callable types — no loan,
    reservation, `⊥`, symbolic value or conditional; the lifetimes of borrows and
    ADTs are free; ADTs are declared; under a function-pointer binder, the
    constraints are closed once opened, and the opened components are in the
    fragment at every opening fresh for a cofinite set. Proof-only. -/
inductive Value.CallFrag (D : DeclCtx) : Value → Prop where
  | lit {l : Literal.Ty} : Value.CallFrag D (.lit l)
  | var {a : String} : Value.CallFrag D (.var a)
  | tuple {τs : List Value} : (∀ τ ∈ τs, Value.CallFrag D τ) → Value.CallFrag D (.tuple τs)
  | box {τ : Value} : Value.CallFrag D τ → Value.CallFrag D (.box τ)
  | shrBorrow {a : Option Lifetime} {τ : Value} :
      Value.CallFrag D τ → Value.CallFrag D (.shrBorrow a τ)
  | mutBorrow {a : Option Lifetime} {τ_p τ_c : Value} :
      Value.CallFrag D τ_p → Value.CallFrag D τ_c →
      Value.CallFrag D (.mutBorrow a τ_p τ_c)
  | adt {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value} :
      D.HasTypeDecl T T_d → (∀ τ ∈ τs, Value.CallFrag D τ) →
      Value.CallFrag D (.adt T (αs.map LftVar.ofOpt) τs)
  | cons {T : String} {n : Nat} {τs υs : List Value} :
      (∀ υ ∈ υs, Value.CallFrag D υ) → Value.CallFrag D (.cons T n τs υs)
  | fnPtr {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
      (L : Finset Lifetime) :
      (∀ βs : List Lifetime, βs.length = n →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C)) →
      (∀ βs, Fresh n βs (L ∪ (Value.fnPtr n C τs τ).allLifetimes) →
        ∀ τ' ∈ τs, Value.CallFrag D (τ'.openBody (βs.map some))) →
      (∀ βs, Fresh n βs (L ∪ (Value.fnPtr n C τs τ).allLifetimes) →
        Value.CallFrag D (τ.openBody (βs.map some))) →
      Value.CallFrag D (.fnPtr n C τs τ)

/-- **Callable well-formed types are in the callable fragment**, for any
    liveness predicate invariant under renaming (by induction on the number of
    nodes: the opened components of a function pointer are callable and well
    formed at every fresh opening). -/
theorem Value.CallableAt.callFrag_nodes {D : DeclCtx} (hD : D.WellFormed)
    {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ)) :
    ∀ (N : Nat) (τ : Value), τ.nodes < N → ∀ {Δ : TyVarCtx} {Γ : LftCtx},
      τ.CallableAt D Δ (live := live) Γ → τ.WellFormed D Δ → τ.CallFrag D := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
    intro τ hN Δ Γ h hw
    have h₀ := h
    cases h with
    | lit heq => subst heq; exact .lit
    | var heq _ => subst heq; exact .var
    | tuple heq hτs =>
        subst heq
        simp only [Value.nodes] at hN
        rw [Value.WellFormed.tuple_iff] at hw
        refine .tuple fun τ' hτ' => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
        exact IH _ (by have := Values.nodes_getElem_le _ i hi; omega) (hτs i hi) (hw _ hτ')
    | mutBorrow heq _ hp hc =>
        subst heq
        simp only [Value.nodes] at hN
        rw [Value.WellFormed.mutBorrow_iff] at hw
        exact .mutBorrow (IH _ (by omega) hp hw.2.1) (IH _ (by omega) hc hw.2.2.1)
    | shrBorrow heq _ hτ =>
        subst heq
        simp only [Value.nodes] at hN
        rw [Value.WellFormed.shrBorrow_iff] at hw
        exact .shrBorrow (IH _ (by omega) hτ hw.1)
    | box heq hτ =>
        subst heq
        simp only [Value.nodes] at hN
        rw [Value.WellFormed.box_iff] at hw
        exact .box (IH _ (by omega) hτ hw)
    | adt heq hd _ _ hτs =>
        subst heq
        simp only [Value.nodes] at hN
        have hw' := (Value.WellFormed.adt_iff.mp hw).2.1
        refine .adt hd fun τ' hτ' => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
        exact IH _ (by have := Values.nodes_getElem_le _ i hi; omega) (hτs i hi) (hw' _ hτ')
    | cons heq hυs =>
        subst heq
        simp only [Value.nodes] at hN
        have hw' := (Value.WellFormed.cons_iff.mp hw).2.2
        refine .cons fun υ hυ => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hυ
        exact IH _ (by have := Values.nodes_getElem_le _ i hi; omega) (hυs i hi) (hw' _ hυ)
    | fnPtr heq _ _ _ =>
        subst heq
        simp only [Value.nodes] at hN
        refine .fnPtr Γ.lifetimes (fun βs hβ => (hw.fnPtr_at hD hβ).1)
          (fun βs hfr τ' hτ' => ?_) (fun βs hfr => ?_)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
          exact IH _ (by rw [Value.nodes_openBody]; have := Values.nodes_getElem_le _ i hi; omega)
            ((Value.CallableAt.fnPtr_forall hl h₀ hfr).1 _ (List.getElem_mem hi))
            ((hw.fnPtr_at hD hfr.1).2.1 _ (List.getElem_mem hi))
        · exact IH _ (by rw [Value.nodes_openBody]; omega)
            (Value.CallableAt.fnPtr_forall hl h₀ hfr).2 (hw.fnPtr_at hD hfr.1).2.2

/-- `Value.CallableAt.callFrag_nodes`, without the node bound. -/
theorem Value.CallableAt.callFrag {D : DeclCtx} (hD : D.WellFormed)
    {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value} (h : τ.CallableAt D Δ (live := live) Γ)
    (hw : τ.WellFormed D Δ) : τ.CallFrag D :=
  Value.CallableAt.callFrag_nodes hD hl (τ.nodes + 1) τ (Nat.lt_succ_self _) h hw

/-- `callable(𝒟, Δ, Γ, τ)` and `well_formed(𝒟, Δ, τ)` put `τ` in the callable
    fragment. -/
theorem Value.Callable.callFrag {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : Value} (h : τ.Callable D Δ Γ) (hw : τ.WellFormed D Δ) :
    τ.CallFrag D :=
  Value.CallableAt.callFrag hD (fun ρ Γ α h => by
      rcases α with _ | a
      · exact h.elim
      · exact (LftLive.substLifetimes_iff (ρ := ρ)).mpr h) h hw

/-- **The callable fragment is closed under instantiation** of a declaration's
    binders (`σ(τ)`, `Value.substDecl`) with arbitrary optional lifetimes (`∅` and
    dead lifetimes included) and closed type arguments of the fragment: e.g. a
    declared signature type instantiated at the stored lifetimes of a function
    pointer. -/
theorem Value.CallFrag.substDecl {D : DeclCtx} {f : Value} (hf : f.CallFrag D) :
    ∀ {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value},
      (∀ τ ∈ τs, τ.Closed) → (∀ τ ∈ τs, τ.CallFrag D) →
      (f.substDecl T_d (αs.map LftVar.ofOpt) τs).CallFrag D := by
  induction hf with
  | lit => intros; simp only [Value.substDecl]; exact .lit
  | @var a =>
      intro T_d αs τs _ hτ
      simp only [Value.substDecl]
      cases hta : T_d.tyArg τs a with
      | none => exact .var
      | some v => exact hτ v (TypeDecl.tyArg_some_mem hta)
  | tuple _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      refine .tuple fun τ' hτ' => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
      exact ih x hx hc hτ
  | box _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      exact .box (ih hc hτ)
  | shrBorrow _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .shrBorrow (ih hc hτ)
  | mutBorrow _ _ ihp ihc =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .mutBorrow (ihp hc hτ) (ihc hc hτ)
  | adt hd _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt hd fun τ' hτ' => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
      exact ih x hx hc hτ
  | cons _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      refine .cons fun τ' hτ' => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
      exact ih x hx hc hτ
  | @fnPtr n C fs f₀ L hC _ _ ihs ih =>
      intro T_d αs τs hc hτ
      obtain ⟨-, hfsv, hf₀v⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
        (τs := fs) (τ := f₀)
      rw [Value.substDecl_fnPtr_eq]
      refine .fnPtr (L ∪ T_d.boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes)
        (fun βs hβ => ?_) (fun βs hfr τ' hτ' => ?_) (fun βs hfr => ?_)
      · obtain ⟨γs, hγs⟩ := Fresh.exists (T_d.boundLifetimes ∪ LftVarConstraint.lifetimes C) n
        have hcl := LftVarConstraint.closed_openBody_substConstraints_extendOpt
          (fun γ hb hm => hγs.not_mem hb (Finset.mem_union_left _ hm))
          (fun γ hb hm => hγs.not_mem hb (Finset.mem_union_right _ hm)) (hC γs hγs.1) αs
        exact (LftVarConstraint.closed_openLft_congr (k := 0) (by simp [hβ, hγs.1]) _).mp hcl
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
        have hT : ∀ γ ∈ βs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
          hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
        have hfr' : Fresh n βs (L ∪ (Value.fnPtr n C fs f₀).allLifetimes) :=
          hfr.mono fun y hy => by simp only [Finset.mem_union] at hy ⊢; tauto
        rw [Value.substDecl_openBody_extendOpt hT
          (fun γ hb hm => hfr.not_mem hb (by
            have := hfsv x hx γ hm
            simp only [Finset.mem_union]; tauto)) αs hc]
        exact ihs βs hfr' x hx hc hτ
      · have hT : ∀ γ ∈ βs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
          hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
        have hfr' : Fresh n βs (L ∪ (Value.fnPtr n C fs f₀).allLifetimes) :=
          hfr.mono fun y hy => by simp only [Finset.mem_union] at hy ⊢; tauto
        rw [Value.substDecl_openBody_extendOpt hT
          (fun γ hb hm => hfr.not_mem hb (by
            have := hf₀v γ hm
            simp only [Finset.mem_union]; tauto)) αs hc]
        exact ih βs hfr' hc hτ

/-! ### L2 -/

/-- `τ` and `τ'` are subtypes of each other in `Γ`, for both subtyping
    judgements (`Subtype` at every index `Α`, and `SharedSubtype`). Proof-only. -/
structure SubtypeEquiv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ τ' : Value) : Prop where
  le : ∀ Α, Subtype D Δ Γ Α τ τ'
  ge : ∀ Α, Subtype D Δ Γ Α τ' τ
  shrLe : SharedSubtype D Δ Γ τ τ'
  shrGe : SharedSubtype D Δ Γ τ' τ

namespace SubtypeEquiv

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}

theorem refl (τ : Value) : SubtypeEquiv D Δ Γ τ τ :=
  ⟨fun _ => .refl rfl, fun _ => .refl rfl, .refl rfl, .refl rfl⟩

theorem symm (h : SubtypeEquiv D Δ Γ τ τ') : SubtypeEquiv D Δ Γ τ' τ :=
  ⟨h.ge, h.le, h.shrGe, h.shrLe⟩

theorem trans {τ'' : Value} (h : SubtypeEquiv D Δ Γ τ τ')
    (h' : SubtypeEquiv D Δ Γ τ' τ'') : SubtypeEquiv D Δ Γ τ τ'' :=
  ⟨fun Α => .transRule (h.le Α) (h'.le Α), fun Α => .transRule (h'.ge Α) (h.ge Α),
    .transRule h.shrLe h'.shrLe, .transRule h'.shrGe h.shrGe⟩

/-- `subtype(𝒟, Δ, Γ, variance, ·, ·)` in both directions, at every variance. -/
theorem subtypeV (h : SubtypeEquiv D Δ Γ τ τ') (v : Variance) :
    SubtypeV D Δ Γ v τ τ' ∧ SubtypeV D Δ Γ v τ' τ := by
  cases v with
  | covariant => exact ⟨.covariant (h.le ∅), .covariant (h.ge ∅)⟩
  | contravariant => exact ⟨.contravariant (h.ge ∅), .contravariant (h.le ∅)⟩
  | invariant => exact ⟨.invariant (h.le ∅) (h.ge ∅), .invariant (h.ge ∅) (h.le ∅)⟩

/-- `shared_subtype(𝒟, Δ, Γ, variance, ·, ·)` in both directions, at every
    variance. -/
theorem sharedSubtypeV (h : SubtypeEquiv D Δ Γ τ τ') (v : Variance) :
    SharedSubtypeV D Δ Γ v τ τ' ∧ SharedSubtypeV D Δ Γ v τ' τ := by
  cases v with
  | covariant => exact ⟨.covariant h.shrLe, .covariant h.shrGe⟩
  | contravariant => exact ⟨.contravariant h.shrGe, .contravariant h.shrLe⟩
  | invariant => exact ⟨.invariant h.shrLe h.shrGe, .invariant h.shrGe h.shrLe⟩

/-- Subtyping between equivalent endpoints. -/
theorem subtype {σ σ' : Value} (h : SubtypeEquiv D Δ Γ τ τ') (h' : SubtypeEquiv D Δ Γ σ σ')
    {Α : LftSet} (hs : Subtype D Δ Γ Α τ σ) : Subtype D Δ Γ Α τ' σ' :=
  .transRule (h.ge Α) (.transRule hs (h'.le Α))

/-- Shared subtyping between equivalent endpoints. -/
theorem sharedSubtype {σ σ' : Value} (h : SubtypeEquiv D Δ Γ τ τ')
    (h' : SubtypeEquiv D Δ Γ σ σ') (hs : SharedSubtype D Δ Γ τ σ) :
    SharedSubtype D Δ Γ τ' σ' :=
  .transRule h.shrGe (.transRule hs h'.shrLe)

end SubtypeEquiv

/-- `τs[k] ↦ g(τs[k])` componentwise. -/
private theorem SubtypeEquiv.getElem_map {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {g : Option Lifetime → Option Lifetime} {τs : List Value}
    (h : ∀ k (hk : k < τs.length),
      SubtypeEquiv D Δ Γ τs[k] (τs[k].mapOptLifetimesNoLayout g))
    (k : Nat) (hk : k < τs.length) (hk' : k < (τs.map (Value.mapOptLifetimesNoLayout g)).length) :
    SubtypeEquiv D Δ Γ τs[k] (τs.map (Value.mapOptLifetimesNoLayout g))[k] := by
  rw [List.getElem_map]; exact h k hk

/-- **L2 (dead renaming), finitely supported form.** If `g` only moves
    lifetimes dead in `Γ` to lifetimes dead in `Γ`, inside a finite set `X`, then
    every type `τ` of the callable fragment is equivalent to `g(τ)` for both
    subtyping judgements, at every index (`doc/BC/06-subtyping.typ`:
    `Subtype-*`/`SharedSubtype-*` rules; borrow and ADT lifetimes through
    `Lft-Dead-Le`; `Subtype-FnPtr` opened at lifetimes fresh for `X`). -/
theorem Value.CallFrag.deadRename {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} {X : Finset Lifetime} {τ : Value}
    (hf : τ.CallFrag D) :
    ∀ Γ, LftDeadMap Γ g X → SubtypeEquiv D Δ Γ τ (τ.mapOptLifetimesNoLayout g) := by
  induction hf with
  | lit =>
      intro Γ _
      simp only [Value.mapOptLifetimesNoLayout]
      exact SubtypeEquiv.refl _
  | var =>
      intro Γ _
      simp only [Value.mapOptLifetimesNoLayout]
      exact SubtypeEquiv.refl _
  | @tuple τs _ ih =>
      intro Γ hg
      have hτ := SubtypeEquiv.getElem_map (fun k hk => ih _ (List.getElem_mem hk) Γ hg)
      have hlen : τs.length = (τs.map (Value.mapOptLifetimesNoLayout g)).length := by simp
      simp only [Value.mapOptLifetimesNoLayout]
      refine ⟨fun Α => .tuple rfl rfl hlen fun k hk => (hτ k hk _).le Α,
        fun Α => .tuple rfl rfl hlen.symm fun k hk => ?_,
        .tuple rfl rfl hlen fun k hk => (hτ k hk _).shrLe,
        .tuple rfl rfl hlen.symm fun k hk => ?_⟩
      · exact (hτ k (by simpa using hk) hk).ge Α
      · exact (hτ k (by simpa using hk) hk).shrGe
  | box _ ih =>
      intro Γ hg
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih Γ hg
      simp only [Value.mapOptLifetimesNoLayout]
      exact ⟨fun Α => .box rfl rfl (h₁ Α), fun Α => .box rfl rfl (h₂ Α), .box rfl rfl h₃,
        .box rfl rfl h₄⟩
  | @shrBorrow a _ _ ih =>
      intro Γ hg
      obtain ⟨-, -, h₃, h₄⟩ := ih Γ hg
      obtain ⟨hge, hge'⟩ := hg.move.ge a
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_coe]
      exact ⟨fun _ => .shrBorrow rfl rfl hge h₃, fun _ => .shrBorrow rfl rfl hge' h₄,
        .shrBorrow rfl rfl hge h₃, .shrBorrow rfl rfl hge' h₄⟩
  | @mutBorrow a _ _ _ _ ihp ihc =>
      intro Γ hg
      obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := ihp Γ hg
      obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := ihc Γ hg
      obtain ⟨hge, hge'⟩ := hg.move.ge a
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_coe]
      exact ⟨fun _ => .mutBorrow rfl rfl hge (hp₂ ∅) (hc₁ _),
        fun _ => .mutBorrow rfl rfl hge' (hp₁ ∅) (hc₂ _),
        .mutBorrow rfl rfl hge hp₄ hc₃, .mutBorrow rfl rfl hge' hp₃ hc₄⟩
  | @adt T T_d αs τs hd _ ih =>
      intro Γ hg
      have hτ := SubtypeEquiv.getElem_map (fun k hk => ih _ (List.getElem_mem hk) Γ hg)
      have hα : ∀ i (hi : i < αs.length) (hi' : i < (αs.map g).length) (v : Variance),
          LftComp Γ v αs[i] (αs.map g)[i] ∧ LftComp Γ v (αs.map g)[i] αs[i] := by
        intro i hi hi' v
        rw [List.getElem_map]
        exact hg.move.lftComp v _
      have hlα : αs.length = (αs.map g).length := by simp
      have hlτ : τs.length = (τs.map (Value.mapOptLifetimesNoLayout g)).length := by simp
      have hmap : (Value.adt T (αs.map LftVar.ofOpt) τs).mapOptLifetimesNoLayout g =
          .adt T ((αs.map g).map LftVar.ofOpt) (τs.map (Value.mapOptLifetimesNoLayout g)) := by
        simp only [Value.mapOptLifetimesNoLayout, List.map_map, Function.comp_def,
          LftVar.mapFree_ofOpt]
      rw [hmap]
      refine ⟨fun Α => .adt rfl rfl hd hlα (fun i hi => (hα i hi _ _).1) hlτ
          (fun j hj => ((hτ j hj _).subtypeV _).1),
        fun Α => .adt rfl rfl hd hlα.symm (fun i hi => ?_) hlτ.symm (fun j hj => ?_),
        .adt rfl rfl hd hlα (fun i hi => (hα i hi _ _).1) hlτ
          (fun j hj => ((hτ j hj _).sharedSubtypeV _).1),
        .adt rfl rfl hd hlα.symm (fun i hi => ?_) hlτ.symm (fun j hj => ?_)⟩
      · exact (hα i (by simpa using hi) hi _).2
      · exact ((hτ j (by simpa using hj) hj).subtypeV _).2
      · exact (hα i (by simpa using hi) hi _).2
      · exact ((hτ j (by simpa using hj) hj).sharedSubtypeV _).2
  | @cons T n τs υs _ ih =>
      intro Γ hg
      have hυ := SubtypeEquiv.getElem_map (fun k hk => ih _ (List.getElem_mem hk) Γ hg)
      have hlen : υs.length = (υs.map (Value.mapOptLifetimesNoLayout g)).length := by simp
      have hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs[j] := fun _ _ => .refl rfl
      simp only [Value.mapOptLifetimesNoLayout]
      refine ⟨fun Α => .cons rfl rfl rfl hc hlen fun k hk => (hυ k hk _).le Α,
        fun Α => .cons rfl rfl rfl hc hlen.symm fun k hk => ?_,
        .cons rfl rfl rfl hc hlen fun k hk => (hυ k hk _).shrLe,
        .cons rfl rfl rfl hc hlen.symm fun k hk => ?_⟩
      · exact (hυ k (by simpa using hk) hk).ge Α
      · exact (hυ k (by simpa using hk) hk).shrGe
  | @fnPtr n C τs τ L hC _ _ ihs ih =>
      intro Γ hg
      classical
      obtain ⟨βs, hβs⟩ := Fresh.exists
        (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes ∪ X ∪ L) n
      have hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes) :=
        hβs.mono (by intro x; simp only [Finset.mem_union]; tauto)
      have hfr' : Fresh n βs (Γ.lifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes) :=
        hβs.mono (by intro x; simp only [Finset.mem_union]; tauto)
      have hfrL : Fresh n βs (L ∪ (Value.fnPtr n C τs τ).allLifetimes) :=
        hβs.mono (by intro x; simp only [Finset.mem_union]; tauto)
      have hβX : ∀ β ∈ βs, β ∉ X := fun β hβ hX =>
        hβs.not_mem hβ (by simp only [Finset.mem_union]; tauto)
      have hlen : βs.length = n := hβs.1
      have hfix : (βs.map some).map g = βs.map some := by
        rw [List.map_map]
        refine List.map_congr_left fun β hβ => ?_
        by_contra hne
        have hne' : g (some β) ≠ some β := hne
        exact hβX β hβ (hg.supp (some β) hne' β rfl)
      have hcomm : ∀ σ : Value, (σ.mapOptLifetimesNoLayout g).openBody (βs.map some) =
          (σ.openBody (βs.map some)).mapOptLifetimesNoLayout g := fun σ =>
        (Value.mapOptLifetimesNoLayout_openLft g _ hfix σ 0).symm
      have hv₁ : (Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g =
          .fnPtr n (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimesNoLayout g))
            (τ.mapOptLifetimesNoLayout g) := by
        simp only [Value.mapOptLifetimesNoLayout]
      have hC₀ := hC βs hlen
      have hC₁ : LftVarConstraint.Closed
          (LftVarConstraint.openBody (βs.map some) (LftVarConstraint.mapFree g C)) :=
        (LftVarConstraint.closed_openLft_mapFree g 0 _ C).mpr hC₀
      have hopen := LftVarConstraint.openFree_mapFree g hfix hC₀
      have hg₁ := hg.extend hβX
        (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))
      have hg₂ := hg.extend hβX (LftVarConstraint.openFree (βs.map some) C)
      have hsat₁ : (Γ.extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree g C))).SatisfiesList
            (LftVarConstraint.openFree (βs.map some) C) := by
        refine (hg₁.move.satisfiesList_iff _).mp ?_
        rw [← hopen]
        exact LftCtx.extend_satisfiesList_self _ _ _
      have hsat₂ : (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)).SatisfiesList
            (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C)) := by
        rw [hopen]
        exact (hg₂.move.satisfiesList_iff _).mpr (LftCtx.extend_satisfiesList_self _ _ _)
      have hin : ∀ Γ', LftDeadMap Γ' g X → ∀ k (hk : k < τs.length)
          (hk' : k < (τs.map (Value.mapOptLifetimesNoLayout g)).length),
          SubtypeEquiv D Δ Γ' (τs[k].openBody (βs.map some))
            ((τs.map (Value.mapOptLifetimesNoLayout g))[k].openBody (βs.map some)) := by
        intro Γ' hg' k hk hk'
        rw [List.getElem_map, hcomm]
        exact ihs βs hfrL _ (List.getElem_mem hk) Γ' hg'
      have hout : ∀ Γ', LftDeadMap Γ' g X →
          SubtypeEquiv D Δ Γ' (τ.openBody (βs.map some))
            ((τ.mapOptLifetimesNoLayout g).openBody (βs.map some)) := by
        intro Γ' hg'
        rw [hcomm]
        exact ih βs hfrL Γ' hg'
      have hlenm : τs.length = (τs.map (Value.mapOptLifetimesNoLayout g)).length := by simp
      refine ⟨fun Α => ?_, fun Α => ?_, ?_, ?_⟩
      · exact .fnPtr rfl hv₁ hlenm hfr hC₁ rfl hC₀ hsat₁
          (fun k hk => (hin _ hg₁ k hk _).ge ∅) ((hout _ hg₁).le ∅)
      · exact .fnPtr hv₁ rfl hlenm.symm hfr' hC₀ rfl hC₁ hsat₂
          (fun k hk => (hin _ hg₂ k (by simpa using hk) hk).le ∅) ((hout _ hg₂).ge ∅)
      · exact .fnPtr rfl hv₁ hlenm hfr hC₁ rfl hC₀ hsat₁
          (fun k hk => (hin _ hg₁ k hk _).shrGe) (hout _ hg₁).shrLe
      · exact .fnPtr hv₁ rfl hlenm.symm hfr' hC₀ rfl hC₁ hsat₂
          (fun k hk => (hin _ hg₂ k (by simpa using hk) hk).shrLe) (hout _ hg₂).shrGe

/-- **L2 (dead renaming).** If `g` only moves lifetimes dead in `Γ` (`∅`
    included) to lifetimes dead in `Γ`, every type `τ` of the callable fragment
    is equivalent to `g(τ)` in `Γ` for both subtyping judgements, at every index.
    The map need not be finitely supported (e.g. the collapse map): it is first
    restricted to the lifetimes of `τ`. -/
theorem Value.CallFrag.deadMove {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {g : Option Lifetime → Option Lifetime} {τ : Value} (hf : τ.CallFrag D)
    (hg : LftDeadMove Γ g) : SubtypeEquiv D Δ Γ τ (τ.mapOptLifetimesNoLayout g) := by
  classical
  let S := τ.allLifetimes
  let g₀ : Option Lifetime → Option Lifetime := fun a =>
    match a with
    | none => g none
    | some x => if x ∈ S then g (some x) else some x
  have heq : τ.mapOptLifetimesNoLayout g = τ.mapOptLifetimesNoLayout g₀ :=
    Value.mapOptLifetimesNoLayout_congr (f := g) (g := g₀) rfl τ fun x hx => by
      show g (some x) = if x ∈ S then g (some x) else some x
      rw [if_pos hx]
  let X : Finset Lifetime :=
    S ∪ S.biUnion (fun x => (g (some x)).toList.toFinset) ∪ (g none).toList.toFinset
  have hX : LftDeadMap Γ g₀ X := by
    refine ⟨fun a ha => ?_, fun a ha x hx => ?_, fun a ha x hx => ?_⟩
    · rcases a with _ | x
      · exact hg none ha
      · by_cases hxS : x ∈ S
        · simp only [g₀, hxS, if_true] at ha ⊢
          exact hg _ ha
        · simp [g₀, hxS] at ha
    · subst hx
      by_cases hxS : x ∈ S
      · simp only [X, Finset.mem_union]; tauto
      · simp [g₀, hxS] at ha
    · rcases a with _ | y
      · simp only [g₀] at hx
        simp [X, hx]
      · by_cases hyS : y ∈ S
        · simp only [g₀, hyS, if_true] at hx
          simp only [X, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inl (Or.inr ⟨y, hyS, by simp [hx]⟩)
        · simp [g₀, hyS] at ha
  rw [heq]
  exact hf.deadRename Γ hX

/-- **L2 for callable types.** A callable, well-formed type `τ` (callable in any
    context `Γc`: `callable(𝒟, Δ, Γc, τ)`, `doc/BC/09-callable.typ`) is
    equivalent to `g(τ)` in `Γ`, for both subtyping judgements and every index,
    whenever `g` only moves lifetimes dead in `Γ` to lifetimes dead in `Γ`. -/
theorem Value.Callable.deadMove {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γc Γ : LftCtx} {g : Option Lifetime → Option Lifetime} {τ : Value}
    (hc : τ.Callable D Δ Γc) (hw : τ.WellFormed D Δ) (hg : LftDeadMove Γ g) :
    SubtypeEquiv D Δ Γ τ (τ.mapOptLifetimesNoLayout g) :=
  (hc.callFrag hD hw).deadMove hg

/-- `Value.Callable.deadMove`, for any liveness predicate of `callable`
    invariant under renaming (e.g. validity, as in the LLBCα well-formedness of
    function pointers). -/
theorem Value.CallableAt.deadMove {D : DeclCtx} (hD : D.WellFormed)
    {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ))
    {Δ : TyVarCtx} {Γc Γ : LftCtx} {g : Option Lifetime → Option Lifetime} {τ : Value}
    (hc : τ.CallableAt D Δ (live := live) Γc) (hw : τ.WellFormed D Δ)
    (hg : LftDeadMove Γ g) : SubtypeEquiv D Δ Γ τ (τ.mapOptLifetimesNoLayout g) :=
  (hc.callFrag hD hl hw).deadMove hg

end BorrowCheck.BC

end
