module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.BC.Proofs.ForgetInversion

/-!
# NORM through a loan spine of a crossed borrow's content (R27.12 F2; R18.1, R18.2)

The BC part of the loan-spine crossing. A crossed mutable borrow `E₂` has a stored form
`Θ ⊢ w₂ ≤ τ₂`. A NORM rewrites, at a congruence path of `w₂` (boxes, mutable-borrow currents,
tuple and constructor fields, mutable and shared loan contents, conditional branches;
`BC.Ty.NormPath`), the node `&a mut (τ_p | τ_c)` into `&∅ mut (τ_p | τ_c)`.

`BC.SubtypeTF.normPath` keeps the form, in every context `Θ` *below* a reference context `Θ₀`
(`BC.CtxBelow`: `Θ₀` with lifetimes killed), at every index, under the condition **F1′**: no
lifetime of the target, of the index, nor of the crossed promises and shared-loan regions of the
spine, is above a lifetime of `Θ₀` that is live and below `a` (`BC.NormBad`). At the leaf this
makes the target's region dead and the content's index filter empty: the correct form of F1's
non-empty index. Subtype-Bot and Subtype-MutableLoan-RightForget on the way (the "⊥ case") are
re-derived by the same induction on forgettability (`BC.Forgettable.normPath`), from `M`'s full
form `Θ₀ ⊢ τ_c ≤ τ_p` (R18.1, "Subtype-Bot using `M`'s full form").

Not covered (the derivation leaves the spine): a constructor application compared against a
folded ADT (Subtype-Cons-Adt: its field types are an instantiation, `hFT`), and reserved loans
(not on `BC.Ty.NormPath`). Proof-only; no rule changes.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `μ` is above a lifetime that is live in `Θ₀` and below `a`: the lifetimes whose presence in a
    crossed promise or index can make `&∅ mut ≤ …` fail (R27.12 F1). -/
def NormBad (Θ₀ : LftCtx) (a : Lifetime) (μ : Option Lifetime) : Prop :=
  ∃ γ ∈ Θ₀.live, LftLe Θ₀ (some γ) (some a) ∧ LftLe Θ₀ (some γ) μ

/-- No lifetime of the type `τ` is `NormBad`. -/
def NormTgtOK (Θ₀ : LftCtx) (a : Lifetime) (τ : Ty) : Prop :=
  ∀ x ∈ τ.lifetimes, ¬ NormBad Θ₀ a (some x)

/-- No member of the index `Α` is `NormBad`. -/
def NormIdxOK (Θ₀ : LftCtx) (a : Lifetime) (Α : LftSet) : Prop :=
  ∀ μ ∈ Α, ¬ NormBad Θ₀ a μ

/-- `Θ` is `Θ₀` with lifetimes killed: it weakens `Θ₀`, has fewer live lifetimes, and its
    lifetime order on a live lifetime is `Θ₀`'s. -/
structure CtxBelow (Θ₀ Θ : LftCtx) : Prop where
  le : Ctx.Le Θ₀ Θ
  live : ∀ x ∈ Θ.live, x ∈ Θ₀.live
  lftLe : ∀ x y, LftLe Θ x y → LftDead Θ x ∨ LftLe Θ₀ x y

/-- The congruence path of a NORM in a BC value: `σ'` is `σ` with the node
    `&a mut (τ_p | τ_c)` replaced by `&∅ mut (τ_p | τ_c)`. A crossed mutable borrow's promise
    satisfies `S`, a crossed shared loan's region satisfies `R`. -/
inductive Ty.NormPath (S : Ty → Prop) (R : Option Lifetime → Prop) (a : Lifetime)
    (τp τc : Ty) : Ty → Ty → Prop
  | here : Ty.NormPath S R a τp τc (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc)
  /-- A change invisible to the BC view (inside an activated reserved node, below a hidden
      shared loan that `toBC` drops, …). -/
  | keep {σ : Ty} : Ty.NormPath S R a τp τc σ σ
  | box {σ σ' : Ty} : Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.box σ) (.box σ')
  | mutBorrow {β : Option Lifetime} {p σ σ' : Ty} : S p → Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.mutBorrow β p σ) (.mutBorrow β p σ')
  | tuple {τs : List Ty} {i : Nat} {σ σ' : Ty} : τs[i]? = some σ →
      Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.tuple τs) (.tuple (τs.set i σ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {σ σ' : Ty} :
      υs[k]? = some σ → Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.cons T n τs υs) (.cons T n τs (υs.set k σ'))
  | mutLoan {β : Option Lifetime} {σ σ' : Ty} : Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.mutLoan β σ) (.mutLoan β σ')
  | shrLoan {β : Option Lifetime} {σ σ' : Ty} : R β → Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.shrLoan β σ) (.shrLoan β σ')
  | iteLeft {s : SymbolicId} {σ σ' τ₁ : Ty} : Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.ifThenElse s σ τ₁) (.ifThenElse s σ' τ₁)
  | iteRight {s : SymbolicId} {τ₀ σ σ' : Ty} : Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.ifThenElse s τ₀ σ) (.ifThenElse s τ₀ σ')
  /-- (Round m639A) a field of a present variant of a set of variants. -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {σ σ' : Ty} :
      Variants.lookup V n = some υs → υs[k]? = some σ → Ty.NormPath S R a τp τc σ σ' →
      Ty.NormPath S R a τp τc (.variants T τs V) (.variants T τs (V.set n (some (υs.set k σ'))))

/-! ### The context and the conditions -/

theorem CtxBelow.refl (Θ₀ : LftCtx) : CtxBelow Θ₀ Θ₀ :=
  ⟨Ctx.Le.refl Θ₀, fun _ h => h, fun _ _ h => .inr h⟩

open Classical in
/-- In a killed context, a lifetime order from a lifetime left live is the original one. -/
theorem LftLe.of_killSet {Θ : LftCtx} {A : Finset Lifetime} {x y : Option Lifetime}
    (h : LftLe (Θ.kill A) x y) : LftDead (Θ.kill A) x ∨ LftLe Θ x y := by
  induction h with
  | refl he => exact .inr (.reflOld he)
  | assum hc => exact .inr (.assum (Finset.mem_filter.mp hc).1)
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₁ with hd | h₁'
      · exact .inl hd
      · rcases ih₂ with hd | h₂'
        · exact .inl (hd.leDead h₁)
        · exact .inr (.trans h₁' h₂')
  | deadLe hd => exact .inl hd

open Classical in
theorem CtxBelow.kill {Θ₀ Θ : LftCtx} (h : CtxBelow Θ₀ Θ) (c : Option Lifetime) :
    CtxBelow Θ₀ (Θ.killOpt c) := by
  cases c with
  | none => exact h
  | some c =>
      refine ⟨h.le.trans (Ctx.Le.kill_self Θ (some c)), fun x hx => h.live x
        (Finset.mem_filter.mp hx).1, fun x y hxy => ?_⟩
      rcases LftLe.of_killSet hxy with hd | hle
      · exact .inl hd
      · rcases h.lftLe x y hle with hd | hle'
        · exact .inl ((Ctx.Le.kill_self Θ (some c)).lftDead hd)
        · exact .inr hle'

/-- A lifetime live in `Θ` and below `a` in `Θ` is `NormBad` at every upper bound in `Θ`. -/
theorem CtxBelow.bad {Θ₀ Θ : LftCtx} {a γ : Lifetime} {μ : Option Lifetime}
    (h : CtxBelow Θ₀ Θ) (hγ : γ ∈ Θ.live) (ha : LftLe Θ (some γ) (some a))
    (hμ : LftLe Θ (some γ) μ) : NormBad Θ₀ a μ := by
  have hnd : ¬ LftDead Θ (some γ) := fun hd => by
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn hγ
  exact ⟨γ, h.live γ hγ, (h.lftLe _ _ ha).resolve_left hnd, (h.lftLe _ _ hμ).resolve_left hnd⟩

/-- **The filter below `a` of a safe index has no member.** -/
theorem NormIdxOK.filterLe_a {Θ₀ Θ : LftCtx} {a : Lifetime} {Α : LftSet}
    (hΘ : CtxBelow Θ₀ Θ) (h : NormIdxOK Θ₀ a Α) :
    ∀ γ ∈ LftSet.filterLe Θ (some a) Α, LftDead Θ γ := by
  intro γ hγ
  obtain ⟨hv, hle, δ, hδ, hγδ⟩ := LftSet.mem_filterLe.mp hγ
  cases γ with
  | none => exact (.emptyDead rfl)
  | some γ => exact absurd (hΘ.bad hv hle hγδ) (h δ hδ)

theorem NormIdxOK.filterLe {Θ₀ Θ : LftCtx} {a : Lifetime} {Α : LftSet} (hΘ : CtxBelow Θ₀ Θ)
    (h : NormIdxOK Θ₀ a Α) (μ : Option Lifetime) : NormIdxOK Θ₀ a (LftSet.filterLe Θ μ Α) := by
  intro ν hν hbad
  obtain ⟨hv, -, δ, hδ, hνδ⟩ := LftSet.mem_filterLe.mp hν
  obtain ⟨γ, hγ, hγa, hγν⟩ := hbad
  cases ν with
  | none => exact hv.elim
  | some ν =>
      have hν' : LftLe Θ₀ (some ν) δ := (hΘ.lftLe _ _ hνδ).resolve_left fun hd => by
        cases hd with
        | emptyDead hα_eq => cases hα_eq
        | dead hα_eq hn => cases hα_eq; exact hn hv
      exact h δ hδ ⟨γ, hγ, hγa, .trans hγν hν'⟩

theorem NormIdxOK.insert {Θ₀ : LftCtx} {a : Lifetime} {Α : LftSet} {β : Option Lifetime}
    (h : NormIdxOK Θ₀ a Α) (hβ : ¬ NormBad Θ₀ a β) : NormIdxOK Θ₀ a (insert β Α) := by
  intro μ hμ
  rcases Finset.mem_insert.mp hμ with rfl | hμ
  · exact hβ
  · exact h μ hμ

theorem NormIdxOK.empty {Θ₀ : LftCtx} {a : Lifetime} : NormIdxOK Θ₀ a ∅ :=
  fun _ h => absurd h (Finset.notMem_empty _)

/-- A region `x ≤ a` in `Θ` of a safe target is dead in `Θ`. -/
theorem CtxBelow.dead_of_tgt {Θ₀ Θ : LftCtx} {a : Lifetime} {x : Option Lifetime}
    (hΘ : CtxBelow Θ₀ Θ) (hle : LftLe Θ x (some a))
    (hok : ∀ x', x = some x' → ¬ NormBad Θ₀ a (some x')) : LftDead Θ x := by
  cases x with
  | none => exact (.emptyDead rfl)
  | some x' =>
      by_cases hx : x' ∈ Θ.live
      · exact absurd (hΘ.bad hx hle (.reflOld rfl)) (hok x' rfl)
      · exact .dead rfl hx

/-! ### Lifetimes of the subterms -/

theorem List.mem_foldl_union_lifetimes {τs : List Ty} {τ : Ty} (hτ : τ ∈ τs) :
    ∀ (acc : Finset Lifetime), τ.lifetimes ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  have hmono : ∀ (l : List Ty) (acc : Finset Lifetime),
      acc ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro l
    induction l with
    | nil => intro acc; exact subset_rfl
    | cons x l ih => intro acc; exact Finset.union_subset_left (ih (acc ∪ x.lifetimes))
  induction τs with
  | nil => cases hτ
  | cons x l ih =>
      intro acc
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact (Finset.subset_union_right).trans (hmono l _)
      · exact ih hτ _

theorem NormTgtOK.sub {Θ₀ : LftCtx} {a : Lifetime} {τ τ' : Ty} (h : NormTgtOK Θ₀ a τ)
    (hs : τ'.lifetimes ⊆ τ.lifetimes) : NormTgtOK Θ₀ a τ' :=
  fun x hx => h x (hs hx)

/-- Only dead lifetimes are below `∅`. -/
theorem LftLe.dead_of_le_none {Γ : LftCtx} {x y : Option Lifetime} (h : LftLe Γ x y)
    (hy : y = none) : LftDead Γ x := by
  induction h with
  | refl he => subst he; subst hy; exact (.emptyDead rfl)
  | assum _ => cases hy
  | trans h₁ _ _ ih₂ => exact (ih₂ hy).leDead h₁
  | deadLe hd => exact hd

theorem NormBad.not_none {Θ₀ : LftCtx} {a : Lifetime} : ¬ NormBad Θ₀ a none := by
  rintro ⟨γ, hγ, -, hle⟩
  cases LftLe.dead_of_le_none hle rfl with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact hn hγ

theorem NormTgtOK.region {Θ₀ : LftCtx} {a : Lifetime} {τ : Ty} (h : NormTgtOK Θ₀ a τ)
    {β : Option Lifetime} (hs : ∀ x, β = some x → x ∈ τ.lifetimes) :
    ¬ NormBad Θ₀ a β := by
  cases β with
  | none => exact NormBad.not_none
  | some x => exact h x (hs x rfl)


/-- The free lifetime of a coerced region. -/
theorem mem_freeLifetimes_some {x : Lifetime} :
    x ∈ LftVar.freeLifetimes ((some x : Option Lifetime) : Option LftVar) := by
  simp [LftVar.freeLifetimes, LftVar.toFree?]

/-! ### The path -/

section Path

variable {S : Ty → Prop} {R : Option Lifetime → Prop} {a : Lifetime} {τp τc : Ty}

/-- The NORM path is a congruence replacement (`BC.Ty.ReplaceIn`). -/
theorem Ty.NormPath.replaceIn {σ σ' : Ty} (h : Ty.NormPath S R a τp τc σ σ') :
    Ty.ReplaceIn σ (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) σ' := by
  induction h with
  | here => exact .nil
  | keep => exact .keep
  | box _ ih => exact .box ih
  | mutBorrow _ _ ih => exact .mutBorrow ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ _ ih => exact .shrLoan ih
  | iteLeft _ ih => exact .iteLeft ih
  | iteRight _ ih => exact .iteRight ih
  | variants hl hget _ ih => exact .variants hl hget ih

/-- `a` occurs in the value, unless the path changes nothing. -/
theorem Ty.NormPath.mem_a {σ σ' : Ty} (h : Ty.NormPath S R a τp τc σ σ') :
    σ' = σ ∨ a ∈ σ.lifetimes := by
  induction h with
  | here =>
      refine .inr ?_
      simp only [Ty.lifetimes]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ mem_freeLifetimes_some)
  | keep => exact .inl rfl
  | box _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · exact .inr (by simpa only [Ty.lifetimes] using ih)
  | mutBorrow _ _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (Finset.mem_union_right _ ih)
  | @tuple τs i σ₀ σ₀' hget _ ih =>
      rcases ih with rfl | ih
      · refine .inl ?_
        obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self]
      · simp only [Ty.lifetimes]
        exact .inr (List.mem_foldl_union_lifetimes (List.mem_of_getElem? hget) _ ih)
  | @cons T n τs υs k σ₀ σ₀' hget _ ih =>
      rcases ih with rfl | ih
      · refine .inl ?_
        obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self]
      · simp only [Ty.lifetimes]
        exact .inr (List.mem_foldl_union_lifetimes (List.mem_of_getElem? hget) _ ih)
  | mutLoan _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (Finset.mem_union_right _ ih)
  | shrLoan _ _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (Finset.mem_union_right _ ih)
  | iteLeft _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (Finset.mem_union_left _ ih)
  | iteRight _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (Finset.mem_union_right _ ih)
  | @variants T τs V n υs k σ₀ σ₀' hl hget _ ih =>
      rcases ih with rfl | ih
      · refine .inl ?_
        obtain ⟨_, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        have hV : V[n]? = some (some υs) := by
          unfold Variants.lookup at hl
          exact Option.join_eq_some_iff.mp hl
        obtain ⟨_, eV⟩ := List.getElem?_eq_some_iff.mp hV
        rw [← e₀, List.set_getElem_self, ← eV, List.set_getElem_self]
      · exact .inr (Ty.mem_lifetimes_variants.mpr
          ⟨υs, Variants.lookup_mem hl, σ₀, List.mem_of_getElem? hget, ih⟩)

/-- At a dead `a`, the NORMed value is a subtype of the old one (any index). -/
theorem Ty.NormPath.le_of_dead {D : DeclCtx} {Δ : TyVarCtx} {Θ : LftCtx} {σ σ' : Ty}
    (h : Ty.NormPath S R a τp τc σ σ') (hwf : σ.WellFormed D Δ)
    (hτp : τp.WellFormed D Δ) (hd : LftDead Θ (some a)) {Α : LftSet} :
    SubtypeTF D Δ Θ Α σ' σ :=
  SubtypeTF.replaceIn_le h.replaceIn hwf
    (fun _ => SubtypeTF.mutBorrow_none_le_dead hd hτp)

/-- **The `Refl` case**: a safe target never contains the NORMed borrow at a live `a`. -/
theorem Ty.NormPath.refl_case {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ Θ : LftCtx} {σ σ' : Ty}
    (h : Ty.NormPath S R a τp τc σ σ') (hwf : σ.WellFormed D Δ)
    (hτp : τp.WellFormed D Δ) (hΘ : CtxBelow Θ₀ Θ)
    (hok : NormTgtOK Θ₀ a σ) {Α : LftSet} : SubtypeTF D Δ Θ Α σ' σ := by
  rcases h.mem_a with rfl | hm
  · exact .refl rfl
  · by_cases ha : a ∈ Θ.live
    · exact absurd (hΘ.bad ha (.reflOld rfl) (.reflOld rfl)) (hok a hm)
    · exact h.le_of_dead hwf hτp (.dead rfl ha)

/-- **The NORMed value is compatible with the old one.** -/
theorem Ty.NormPath.compat {D : DeclCtx} {Δ : TyVarCtx} {σ σ' : Ty}
    (h : Ty.NormPath S R a τp τc σ σ') (hwf : σ.WellFormed D Δ) : Compat D σ σ' := by
  induction h with
  | here => exact .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)
  | keep => exact .reflOld rfl
  | box _ ih => exact .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hwf))
  | mutBorrow _ _ ih =>
      exact .mutBorrow rfl rfl (.reflOld rfl) (ih (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1)
  | @tuple τs i σ₀ σ₀' hget _ ih =>
      have h₁ := ih (Ty.WellFormed.tuple_iff.mp hwf σ₀ (List.mem_of_getElem? hget))
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        have e₀ : τs[j] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
        simp only [List.getElem_set_self, e₀]
        exact h₁
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact .reflOld rfl
  | @cons T n τs υs k υ υ' hget _ ih =>
      obtain ⟨-, ⟨T_d, hT, hτ, hn, hlen, hcomp⟩, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have h₁ := ih (hwfυs υ (List.mem_of_getElem? hget))
      have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
      have hlenF : υs.length = (T_d.ctor n).fields.length := by
        rw [← hlen]
        simp [TypeDecl.fieldTypes, Constructor.length_types]
      have hft : ∀ j (hj : j < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none)
          τs).length) (hj' : j < (T_d.ctor n).fields.length),
          (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[j] =
            Ty.subst (T_d.substParams (List.replicate T_d.lifetimes.length none) τs)
              (T_d.ctor n).fields[j] := by
        intro j hj hj'
        simp [TypeDecl.fieldTypes, Constructor.getElem_types]
      have hA : Compat D (.cons T n τs υs)
          (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) :=
        .consAdt rfl rfl hT (by simp) rfl hτ.symm (fun _ _ => .reflOld rfl) hn rfl hlenF
          (fun j hj => by
            rw [← hft j (hlen ▸ hj) (hlenF ▸ hj)]
            exact .symm (hcomp j (hlen ▸ hj) hj))
      have hB : Compat D (.cons T n τs (υs.set k υ'))
          (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) := by
        refine .consAdt rfl rfl hT (by simp) rfl hτ.symm (fun _ _ => .reflOld rfl) hn rfl
          (by simp [hlenF]) (fun j hj => ?_)
        have hj' : j < υs.length := by simpa using hj
        rw [← hft j (hlen ▸ hj') (hlenF ▸ hj')]
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          have h₂ := hcomp j (hlen ▸ hj') hj'
          rw [e₀] at h₂
          exact .trans (.symm h₁) (.symm h₂)
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact .symm (hcomp j (hlen ▸ hj') hj')
      exact .trans hA (.symm hB)
  | mutLoan _ ih =>
      exact .mutLoan rfl (.symm (.mutLoan rfl (.symm (ih (Ty.WellFormed.mutLoan_iff.mp hwf).1))))
  | shrLoan _ _ ih =>
      exact .shrLoan rfl (.symm (.shrLoan rfl (.symm (ih (Ty.WellFormed.shrLoan_iff.mp hwf).1))))
  | @iteLeft s σ₀ σ₀' τ₁ _ ih =>
      obtain ⟨hc01, hw0, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      have h₁ := ih hw0
      exact .ifThenElse rfl (.symm (.ifThenElse rfl (.symm h₁) (.symm hc01)))
        (.symm (.ifThenElse rfl (.trans (.symm h₁) hc01) (.reflOld rfl)))
  | @iteRight s τ₀ σ₀ σ₀' _ ih =>
      obtain ⟨hc01, -, hw1⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      have h₁ := ih hw1
      exact .ifThenElse rfl (.symm (.ifThenElse rfl (.reflOld rfl) (.trans (.symm h₁) (.symm hc01))))
        (.symm (.ifThenElse rfl hc01 (.symm h₁)))
  | @variants T τs V n υs k σ₀ σ₀' hl hget _ ih =>
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      have h₁ := ih (by rw [← e₀]; exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hk)
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      refine .symm (Compat.variants_of_fields hwf.toL (by simp) fun m ws hm => ?_)
      by_cases hmn : m = n
      · subst hmn
        rw [Variants.lookup_set_self hnV, Option.some.injEq] at hm
        subst hm
        refine ⟨υs, hl, by simp, fun j hj _ => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self, e₀]
          exact .symm h₁
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact .reflOld rfl
      · rw [Variants.lookup_set_ne hmn] at hm
        exact ⟨ws, hm, rfl, fun _ _ _ => .reflOld rfl⟩

end Path


/-! ### The crossing -/

section Crossing

variable {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx} {a : Lifetime} {τp τc : Ty}

/-- The subtyping half of the crossing at a node, for targets smaller than `m`. -/
def NormRecA (D : DeclCtx) (Δ : TyVarCtx) (Θ₀ : LftCtx) (a : Lifetime) (σ σ' : Ty)
    (m : Nat) : Prop :=
  ∀ (Θ : LftCtx) (Α : LftSet) (τ : Ty), sizeOf τ < m → CtxBelow Θ₀ Θ →
    NormIdxOK Θ₀ a Α → NormTgtOK Θ₀ a τ → SubtypeTF D Δ Θ Α σ τ → SubtypeTF D Δ Θ Α σ' τ

/-- The forgettability half of the crossing at a node. -/
def NormRecB (D : DeclCtx) (Δ : TyVarCtx) (Θ₀ : LftCtx) (a : Lifetime) (σ σ' : Ty) :
    Prop :=
  ∀ (Θ : LftCtx) (Α : LftSet) (inside : Bool), CtxBelow Θ₀ Θ → NormIdxOK Θ₀ a Α →
    Forgettable D Δ Θ Α inside σ → Forgettable D Δ Θ Α inside σ'

theorem NormTgtOK.of_region {τ : Ty} {β : Option Lifetime}
    (h : NormTgtOK Θ₀ a τ) (hs : LftVar.freeLifetimes (β : Option LftVar) ⊆ τ.lifetimes) :
    ¬ NormBad Θ₀ a β :=
  h.region fun x hx => by subst hx; exact hs mem_freeLifetimes_some

theorem sizeOf_optLftVar_pos (o : Option LftVar) : 0 < sizeOf o := by
  cases o with
  | none => simp
  | some x =>
      simp only [Option.some.sizeOf_spec]
      omega

/-! The target-side rules (Subtype-MutableLoan-Right / -RightForget, SharedLoan-Right,
ReservedLoan-Right, ReservedBorrow-Right, Bot) keep the source and shrink the target, or reach
forgettability. -/

theorem SubtypeTF.norm_mutLoanRight {σ σ' τ' : Ty} {α : Option Lifetime} {Θ : LftCtx}
    {Α : LftSet} (hrec : NormRecA D Δ Θ₀ a σ σ' (sizeOf (Ty.mutLoan α τ')))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α) (hτ : NormTgtOK Θ₀ a (.mutLoan α τ'))
    (h : SubtypeTF D Δ Θ Α σ τ') : SubtypeTF D Δ Θ Α σ' (.mutLoan α τ') :=
  .mutLoanRight rfl rfl (hrec Θ Α τ' (by simp only [Ty.mutLoan.sizeOf_spec]; omega) hΘ hΑ
    (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) h)

theorem SubtypeTF.norm_mutLoanRightForget {σ σ' τ' : Ty} {α : Option Lifetime}
    {Θ : LftCtx} {Α : LftSet} (hrec : NormRecA D Δ Θ₀ a σ σ' (sizeOf (Ty.mutLoan α τ')))
    (hB : NormRecB D Δ Θ₀ a σ σ') (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α)
    (hτ : NormTgtOK Θ₀ a (.mutLoan α τ')) (h : SubtypeTF D Δ (Θ.killOpt α) Α σ τ')
    (hf : Forgettable D Δ Θ Α true σ) : SubtypeTF D Δ Θ Α σ' (.mutLoan α τ') :=
  .mutLoanRightForget rfl rfl
    (hrec (Θ.killOpt α) Α τ' (by simp only [Ty.mutLoan.sizeOf_spec]; omega) (hΘ.kill α) hΑ
      (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) h)
    (hB Θ Α true hΘ hΑ hf)

theorem SubtypeTF.norm_shrLoanRight {σ σ' τ' : Ty} {α : Option Lifetime} {Θ : LftCtx}
    {Α : LftSet} (hrec : NormRecA D Δ Θ₀ a σ σ' (sizeOf (Ty.shrLoan α τ')))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α) (hτ : NormTgtOK Θ₀ a (.shrLoan α τ'))
    (h : SubtypeTF D Δ Θ (insert α Α) σ τ') : SubtypeTF D Δ Θ Α σ' (.shrLoan α τ') :=
  .shrLoanRight rfl rfl (hrec Θ (insert α Α) τ' (by simp only [Ty.shrLoan.sizeOf_spec]; omega)
    hΘ (hΑ.insert (hτ.of_region (by simp only [Ty.lifetimes]; exact Finset.subset_union_left)))
    (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) h)

theorem SubtypeTF.norm_resLoanRight {σ σ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
    {Θ : LftCtx} {Α : LftSet}
    (hrec : NormRecA D Δ Θ₀ a σ σ' (sizeOf (Ty.resLoan α τ_p τ_c β τ_f)))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α)
    (hτ : NormTgtOK Θ₀ a (.resLoan α τ_p τ_c β τ_f)) (hd : LftDead Θ α)
    (hc₁ : Compat D τ_p τ_c) (hc₂ : Compat D τ_c τ_f)
    (h : SubtypeTF D Δ Θ Α σ (.mutLoan β τ_f)) (hw₁ : τ_p.WellFormed D Δ)
    (hw₂ : τ_c.WellFormed D Δ) : SubtypeTF D Δ Θ Α σ' (.resLoan α τ_p τ_c β τ_f) :=
  .resLoanRight rfl hd hc₁ hc₂ (hrec Θ Α _
    (by
      have := sizeOf_optLftVar_pos (α : Option LftVar)
      simp only [Ty.resLoan.sizeOf_spec, Ty.mutLoan.sizeOf_spec]; omega) hΘ hΑ
    (hτ.sub (by
      simp only [Ty.lifetimes]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto)) h) hw₁ hw₂

theorem SubtypeTF.norm_resBorrowRight {σ σ' τ_p τ_f : Ty} {α β : Option Lifetime}
    {Θ : LftCtx} {Α : LftSet}
    (hrec : NormRecA D Δ Θ₀ a σ σ' (sizeOf (Ty.resBorrow α τ_p β τ_f)))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α)
    (hτ : NormTgtOK Θ₀ a (.resBorrow α τ_p β τ_f))
    (h : SubtypeTF D Δ Θ Α σ (.mutBorrow β τ_f τ_p)) (hw : τ_f.WellFormed D Δ) :
    SubtypeTF D Δ Θ Α σ' (.resBorrow α τ_p β τ_f) := by
  have hs : sizeOf (Ty.mutBorrow (β : Option LftVar) τ_f τ_p) <
      sizeOf (Ty.resBorrow (α : Option LftVar) τ_p β τ_f) := by
    simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec]
    have := sizeOf_optLftVar_pos (α : Option LftVar)
    omega
  refine .resBorrowRight rfl (hrec Θ Α _ hs hΘ hΑ (hτ.sub ?_) h) hw
  simp only [Ty.lifetimes]
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  tauto

theorem SubtypeTF.norm_bot {σ σ' τ_b : Ty} {Θ : LftCtx} {Α : LftSet}
    (hB : NormRecB D Δ Θ₀ a σ σ') (hcomp : Compat D σ σ') (hΘ : CtxBelow Θ₀ Θ)
    (hΑ : NormIdxOK Θ₀ a Α) (hf : Forgettable D Δ Θ Α false σ) (hc : Compat D τ_b σ)
    (hw : τ_b.WellFormed D Δ) : SubtypeTF D Δ Θ Α σ' (.bot τ_b) :=
  .bot rfl rfl (hB Θ Α false hΘ hΑ hf) (.trans hc hcomp) hw


/-- The crossing at Subtype-MutableBorrow-Dead-Right: the new node is forgettable and keeps the
    shape. -/
theorem SubtypeTF.norm_mutBorrowDeadRight {σ σ' τ τ_p τ_c : Ty} {Θ : LftCtx} {Α : LftSet}
    {α : Option Lifetime} (hB : NormRecB D Δ Θ₀ a σ σ') (hcomp : Compat D σ σ')
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α) (h1 : τ = .mutBorrow α τ_p τ_c)
    (hd : LftDead Θ α) (hf : Forgettable D Δ Θ Α false σ) (hpc : Compat D τ_p τ_c)
    (hc : Compat D σ (.mutBorrow α τ_p τ_c)) : SubtypeTF D Δ Θ Α σ' τ :=
  .mutBorrowDeadRight h1 hd (hB Θ Α false hΘ hΑ hf) hpc (.trans (.symm hcomp) hc)

/-- The crossing at Subtype-SharedBorrow-Dead-Right. -/
theorem SubtypeTF.norm_shrBorrowDeadRight {σ σ' τ τ_s : Ty} {Θ : LftCtx} {Α : LftSet}
    {α : Option Lifetime} (hB : NormRecB D Δ Θ₀ a σ σ') (hcomp : Compat D σ σ')
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α) (h1 : τ = .shrBorrow α τ_s)
    (hd : LftDead Θ α) (hf : Forgettable D Δ Θ Α false σ)
    (hc : Compat D σ (.shrBorrow α τ_s)) : SubtypeTF D Δ Θ Α σ' τ :=
  .shrBorrowDeadRight h1 hd (hB Θ Α false hΘ hΑ hf) (.trans (.symm hcomp) hc)

/-- `S`, `R` of the crossing: the crossed promises and shared-loan regions are safe. -/
abbrev NormSafePath (Θ₀ : LftCtx) (a : Lifetime) (τp τc : Ty) : Ty → Ty → Prop :=
  Ty.NormPath (NormTgtOK Θ₀ a) (fun β => ¬ NormBad Θ₀ a β) a τp τc

/-- The lifetimes of the instantiated field types of a folded ADT are among its own (a property
    of well-formed declarations, used at Subtype-Cons-Adt). -/
def FieldTypesSafe (D : DeclCtx) (Θ₀ : LftCtx) (a : Lifetime) : Prop :=
  ∀ (T : String) (T_d : TypeDecl) (n : Nat) (αs' : List (Option Lifetime)) (τs' τf : List Ty)
    (k : Nat) (τ : Ty), D.HasTypeDecl T T_d →
    NormTgtOK Θ₀ a (.adt T (αs'.map LftVar.ofOpt) τs') → T_d.fieldTypes n αs' τs' = τf →
    τf[k]? = some τ → NormTgtOK Θ₀ a τ

/-- **Instantiated field types introduce no lifetime** (`Ty.mem_substDecl_lifetimes`): the
    side condition of the crossing at Subtype-Cons-Adt holds for every declaration context. -/
theorem fieldTypesSafe (D : DeclCtx) (Θ₀ : LftCtx) (a : Lifetime) : FieldTypesSafe D Θ₀ a := by
  intro T T_d n αs' τs' τf k τ _ hadt hτf hk x hx
  subst hτf
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem?_map] at hk
  obtain ⟨τ₀, -, rfl⟩ := Option.map_eq_some_iff.mp hk
  rcases Ty.mem_substDecl_lifetimes τ₀ hx with hα | ⟨v, hv, hxv⟩
  · apply hadt x
    simp only [List.mem_map] at hα
    obtain ⟨o, ho, he⟩ := hα
    simp only [Ty.lifetimes]
    refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))
    cases o with
    | none => simp [LftVar.ofOpt] at he
    | some y =>
        simp only [LftVar.ofOpt, Option.map_some, Option.some.injEq, LftVar.free.injEq] at he
        subst he
        exact ⟨LftVar.ofOpt (some y), List.mem_map_of_mem ho,
          by simp [LftVar.ofOpt, LftVar.toFree?]⟩
  · apply hadt x
    simp only [Ty.lifetimes]
    exact Finset.mem_union_right _ (List.mem_foldl_union_lifetimes hv _ hxv)

/-- **The NORM crossing, both halves, by induction on the path.** -/
theorem Ty.NormPath.crossing (hD : D.WellFormed) (hfull : Subtype D Δ Θ₀ ∅ τc τp)
    (hτp : τp.WellFormed D Δ) (hFT : FieldTypesSafe D Θ₀ a) {σ σ' : Ty}
    (hp : NormSafePath Θ₀ a τp τc σ σ') :
    σ.WellFormed D Δ → (∀ m, NormRecA D Δ Θ₀ a σ σ' m) ∧ NormRecB D Δ Θ₀ a σ σ' := by
  induction hp with
  | keep => exact fun _ => ⟨fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  | here =>
      intro hwf
      have hcomp : Compat D (.mutBorrow (some a : Option Lifetime) τp τc)
          (.mutBorrow (none : Option Lifetime) τp τc) := .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)
      have hB : NormRecB D Δ Θ₀ a (.mutBorrow (some a : Option Lifetime) τp τc) (.mutBorrow (none : Option Lifetime) τp τc) := by
        intro Θ Α inside hΘ hΑ hf
        obtain ⟨-, hfc⟩ := hf.mutBorrow_inv hD hwf
        exact .mutBorrow rfl (hfull.mono hΘ.le)
          (hfc.change_alpha fun γ hγ => .inl (hΑ.filterLe_a hΘ γ hγ))
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.mutBorrow (some a : Option Lifetime) τp τc) (.mutBorrow (none : Option Lifetime) τp τc) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (Ty.NormPath.here (S := NormTgtOK Θ₀ a) (R := fun β => ¬ NormBad Θ₀ a β)) hwf hτp hΘ hτ
        | mutBorrow h0 h1 hge hp hc hwfp =>
            simp only [Ty.mutBorrow.injEq] at h0
            obtain ⟨e0, rfl, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            have hb := hΘ.dead_of_tgt hge (fun x hx => hτ x (by
              subst hx
              simp only [Ty.lifetimes]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ mem_freeLifetimes_some)))
            exact .mutBorrow rfl rfl (.deadLe hb) hp
              (hc.retarget_alpha fun γ hγ => .inl (hΑ.filterLe_a hΘ γ hγ)) hwfp
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @box σ₀ σ₀' hp₀ ih =>
      intro hwf
      have hw₀ := Ty.WellFormed.box_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.box hp₀).compat hwf
      have hB : NormRecB D Δ Θ₀ a (.box σ₀) (.box σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .box rfl (ihB Θ Α true hΘ hΑ hh)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.box σ₀) (.box σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.box hp₀) hwf hτp hΘ hτ
        | box h0 h1 hsub =>
            cases h0
            subst h1
            exact .box rfl rfl (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
              (hτ.sub (by simp only [Ty.lifetimes]; exact subset_rfl)) hsub)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @mutBorrow β p σ₀ σ₀' hS hp₀ ih =>
      intro hwf
      obtain ⟨-, -, hw₀, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.mutBorrow hS hp₀).compat hwf
      have hB : NormRecB D Δ Θ₀ a (.mutBorrow β p σ₀) (.mutBorrow β p σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        obtain ⟨hsub, hfc⟩ := hf.mutBorrow_inv hD hwf
        exact .mutBorrow rfl
          (ihA _ (Θ.killOpt β) ∅ p (Nat.lt_succ_self _) (hΘ.kill β) .empty hS
            (hsub.toTransFree hD hw₀)).toSubtype
          (ihB _ _ true hΘ (NormIdxOK.filterLe hΘ hΑ β) hfc)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.mutBorrow β p σ₀) (.mutBorrow β p σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.mutBorrow hS hp₀) hwf hτp hΘ hτ
        | mutBorrow h0 h1 hge hp' hc hwfp =>
            simp only [Ty.mutBorrow.injEq] at h0
            obtain ⟨e0, rfl, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .mutBorrow rfl rfl hge hp'
              (ihA _ Θ _ _ (Nat.lt_succ_self _) hΘ (NormIdxOK.filterLe hΘ hΑ _)
                (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) hc) hwfp
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @tuple τs i σ₀ σ₀' hget hp₀ ih =>
      intro hwf
      have hw₀ := Ty.WellFormed.tuple_iff.mp hwf σ₀ (List.mem_of_getElem? hget)
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.tuple hget hp₀).compat hwf
      have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : τs[i] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
      have hB : NormRecB D Δ Θ₀ a (.tuple τs) (.tuple (τs.set i σ₀')) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        refine .tuple rfl fun j hj => ?_
        have hj' : j < τs.length := by simpa using hj
        by_cases hji : j = i
        · subst hji
          simp only [List.getElem_set_self]
          exact ihB Θ Α inside hΘ hΑ (hh σ₀ (List.mem_of_getElem? hget))
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hh _ (List.getElem_mem hj')
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.tuple τs) (.tuple (τs.set i σ₀')) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.tuple hget hp₀) hwf hτp hΘ hτ
        | @tuple _ _ _ _ _ τs' h0 h1 hlen hall =>
            cases h0
            subst h1
            refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
            have hj' : j < τs.length := by simpa using hj
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              have h₁ := hall j hj'
              rw [e₀] at h₁
              exact ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ (hτ.sub (by
                simp only [Ty.lifetimes]
                exact List.mem_foldl_union_lifetimes (List.getElem_mem _) _)) h₁
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact hall j hj'
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k σ₀ σ₀' hget hp₀ ih =>
      intro hwf
      obtain ⟨-, ⟨T_d, hT, hτd, hn, hlenυd, -⟩, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hw₀ := hwfυs σ₀ (List.mem_of_getElem? hget)
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.cons hget hp₀).compat hwf
      have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : υs[k] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
      have hB : NormRecB D Δ Θ₀ a (.cons T n τs υs) (.cons T n τs (υs.set k σ₀')) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        have hlenυ' : υs.length = (T_d.ctor n).fields.length := by
          simpa [TypeDecl.fieldTypes_eq_substDecl, TypeDecl.fieldTypesExists_eq_substDecl, Constructor.types] using hlenυd.symm
        refine .cons rfl hT hτd hn (by simpa using hlenυ') fun j hj => ?_
        have hj' : j < υs.length := by simpa using hj
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          exact ihB Θ Α inside hΘ hΑ (hh σ₀ (List.mem_of_getElem? hget))
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact hh _ (List.getElem_mem hj')
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.cons T n τs υs) (.cons T n τs (υs.set k σ₀')) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.cons hget hp₀) hwf hτp hΘ hτ
        | cons h0 h1 hlenτ hc' hlenυ hall hw =>
            simp only [Ty.cons.injEq] at h0
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
            subst h1
            rename_i τs' υs'
            refine .cons rfl rfl hlenτ hc' (by simpa using hlenυ) (fun j hj => ?_) hw
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              have h₁ := hall j hj'
              rw [e₀] at h₁
              exact ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ (hτ.sub (by
                simp only [Ty.lifetimes]
                exact List.mem_foldl_union_lifetimes (List.getElem_mem _) _)) h₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
        | @consVariants _ _ _ _ _ _ _ τs' _ υs' V' h0 h1 hcore hlk hlenυ hall =>
            /- round m639A: Subtype-Cons-Variants, the normed field re-checked against its variant's
               field (as Subtype-Cons) -/
            simp only [Ty.cons.injEq] at h0
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
            subst h1
            have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
                SubtypeTF D Δ Θ Α (υs.set k σ₀')[j] υs'[j] := by
              intro j hj hj'
              have hj₀ : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                have h₁ := hall j hj₀
                rw [e₀] at h₁
                exact ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ (hτ.sub fun x hx =>
                  Ty.mem_lifetimes_variants.mpr ⟨_, Variants.lookup_mem hlk, _,
                    List.getElem_mem hj', hx⟩) h₁
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj₀
            have hlen' : (υs.set k σ₀').length = υs'.length := by simpa using hlenυ
            exact .consVariants rfl rfl
              (Subtype.cons_variants_fields hD hcore hwf hlk hlen'
                fun j hj hj' => (hfld j hj hj').toSubtype)
              hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj)
        | consAdt hlτ h0 h1 hT' hlα hlenτ hcomp' hwτ hn' hex hτf hlenυ hall =>
            simp only [Ty.cons.injEq] at h0
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
            subst h1
            refine .consAdt hlτ rfl rfl hT' hlα hlenτ hcomp' hwτ hn' hex hτf (by simpa using hlenυ)
              fun j hj => ?_
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              have h₁ := hall j hj'
              rw [e₀] at h₁
              exact ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
                (hFT _ _ _ _ _ _ j _ hT' hτ hτf (List.getElem?_eq_getElem _)) h₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @mutLoan β σ₀ σ₀' hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.mutLoan_iff.mp hwf).1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.mutLoan (β := β) hp₀).compat hwf
      have hB : NormRecB D Δ Θ₀ a (.mutLoan β σ₀) (.mutLoan β σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨hcond, hfc, -⟩ := hh
        exact .mutLoan rfl (ihB Θ Α inside hΘ hΑ hfc) hcond
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.mutLoan β σ₀) (.mutLoan β σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.mutLoan hp₀) hwf hτp hΘ hτ
        | mutLoan h0 h1 hle hsub =>
            simp only [Ty.mutLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .mutLoan rfl rfl hle (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
              (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) hsub)
        | mutLoanDeadLeft h0 h1 hd hsub =>
            simp only [Ty.mutLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .mutLoanDeadLeft rfl rfl hd (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ hτ hsub)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @shrLoan β σ₀ σ₀' hR hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.shrLoan_iff.mp hwf).1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.shrLoan hR hp₀).compat hwf
      have hB : NormRecB D Δ Θ₀ a (.shrLoan β σ₀) (.shrLoan β σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨hcond, hfc, -⟩ := hh
        exact .shrLoan rfl (by
          have h := ihB Θ _ inside hΘ (hΑ.insert hR) hfc
          rwa [Finset.insert_eq, Finset.union_comm] at h) hcond
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.shrLoan β σ₀) (.shrLoan β σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.shrLoan hR hp₀) hwf hτp hΘ hτ
        | shrLoan h0 h1 hle hsub =>
            simp only [Ty.shrLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .shrLoan rfl rfl hle (ihA _ Θ _ _ (Nat.lt_succ_self _) hΘ
              (hΑ.insert (hτ.of_region (by
                simp only [Ty.lifetimes]; exact Finset.subset_union_left)))
              (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) hsub)
        | shrLoanSubsumed h0 h1 hmem hle hsub =>
            simp only [Ty.shrLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .shrLoanSubsumed rfl rfl hmem hle
              (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ hτ hsub)
        | shrLoanDeadLeft h0 h1 hd hsub =>
            simp only [Ty.shrLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .shrLoanDeadLeft rfl rfl hd (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ hτ hsub)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @iteLeft s σ₀ σ₀' τ₁ hp₀ ih =>
      intro hwf
      obtain ⟨-, hw₀, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.iteLeft (s := s) (τ₁ := τ₁) hp₀).compat hwf
      have hB : NormRecB D Δ Θ₀ a (.ifThenElse s σ₀ τ₁) (.ifThenElse s σ₀' τ₁) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .ifThenElse rfl (ihB Θ Α inside hΘ hΑ hh.1) hh.2
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.ifThenElse s σ₀ τ₁) (.ifThenElse s σ₀' τ₁) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.iteLeft hp₀) hwf hτp hΘ hτ
        | ifThenElse h0 h1 hs0 hs1 =>
            simp only [Ty.ifThenElse.injEq] at h0
            obtain ⟨rfl, rfl, rfl⟩ := h0
            subst h1
            exact .ifThenElse rfl rfl (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
              (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_left)) hs0) hs1
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @iteRight s τ₀ σ₀ σ₀' hp₀ ih =>
      intro hwf
      obtain ⟨-, -, hw₀⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.iteRight (s := s) (τ₀ := τ₀) hp₀).compat hwf
      have hB : NormRecB D Δ Θ₀ a (.ifThenElse s τ₀ σ₀) (.ifThenElse s τ₀ σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .ifThenElse rfl hh.1 (ihB Θ Α inside hΘ hΑ hh.2)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.ifThenElse s τ₀ σ₀) (.ifThenElse s τ₀ σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.iteRight hp₀) hwf hτp hΘ hτ
        | ifThenElse h0 h1 hs0 hs1 =>
            simp only [Ty.ifThenElse.injEq] at h0
            obtain ⟨rfl, rfl, rfl⟩ := h0
            subst h1
            exact .ifThenElse rfl rfl hs0 (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
              (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) hs1)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @variants T τs V n υs k σ₀ σ₀' hl hget hp₀ ih =>
      intro hwf
      have hw₀ : σ₀.WellFormed D Δ := by
        obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀]
        exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hk
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.NormPath.variants (T := T) (τs := τs) hl hget hp₀).compat hwf
      have hB : NormRecB D Δ Θ₀ a (.variants T τs V)
          (.variants T τs (V.set n (some (υs.set k σ₀')))) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact Forgettable.variants_setField_m639 hD hwf hl hf
          (ihB Θ Α inside hΘ hΑ (hh υs (Variants.lookup_mem hl) σ₀ (List.mem_of_getElem? hget)))
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : NormRecA D Δ Θ₀ a (.variants T τs V)
            (.variants T τs (V.set n (some (υs.set k σ₀')))) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        /- round m639A: at a structural target (Subtype-Variants, -Variants-Adt, -Variants-Cons,
           -Variants-Struct), the field step descends to the target's field and rebuilds -/
        have hstep : ((∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
            ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
            SubtypeTF D Δ Θ Α (.variants T τs (V.set n (some (υs.set k σ₀')))) τ := by
          intro hstr
          obtain ⟨τ₀, hs₀, -, hst, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hget
          exact hreb _ (ihA _ Θ Α τ₀ (Nat.lt_succ_self _) hΘ hΑ (hτ.sub hst.lifetimes_subset) hs₀)
        cases h with
        | refl he =>
            subst he
            exact Ty.NormPath.refl_case (.variants hl hget hp₀) hwf hτp hΘ hτ
        | variants _ h1 =>
            exact hstep (.inl ⟨_, _, _, h1⟩)
        | variantsAdt _ h1 =>
            exact hstep (.inr (.inl ⟨_, _, _, h1⟩))
        | variantsCons _ h1 =>
            exact hstep (.inr (.inr ⟨_, _, _, _, h1⟩))
        | variantsStruct _ h1 =>
            exact hstep (.inr (.inr ⟨_, _, _, _, h1⟩))
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.norm_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.norm_shrLoanRight hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.norm_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.norm_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.norm_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.norm_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.norm_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *


/-- **The NORM crossing (trans-free form).** In every context `Θ` below `Θ₀`, at every safe index,
    against every safe target, NORMing `M = &a mut (τ_p | τ_c)` along a safe congruence path of
    the source keeps the subtyping, given `M`'s full form `Θ₀ ⊢ τ_c ≤ τ_p` (used only where the
    derivation reaches Subtype-Bot or Subtype-MutableLoan-RightForget). -/
theorem SubtypeTF.normPath (hD : D.WellFormed) (hfull : Subtype D Δ Θ₀ ∅ τc τp)
    (hτp : τp.WellFormed D Δ)
    {σ σ' : Ty} (hp : NormSafePath Θ₀ a τp τc σ σ') (hwf : σ.WellFormed D Δ)
    {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α)
    (hτ : NormTgtOK Θ₀ a τ) (h : SubtypeTF D Δ Θ Α σ τ) : SubtypeTF D Δ Θ Α σ' τ :=
  (hp.crossing hD hfull hτp (fieldTypesSafe D Θ₀ a) hwf).1 (sizeOf τ + 1) Θ Α τ
    (Nat.lt_succ_self _) hΘ hΑ hτ h

/-- **The NORM crossing** (core form, at the empty index of a stored form, in `Θ₀` itself). -/
theorem Subtype.normPath (hD : D.WellFormed) (hfull : Subtype D Δ Θ₀ ∅ τc τp)
    (hτp : τp.WellFormed D Δ)
    {σ σ' τ : Ty} (hp : NormSafePath Θ₀ a τp τc σ σ') (hwf : σ.WellFormed D Δ)
    (hτ : NormTgtOK Θ₀ a τ) (h : Subtype D Δ Θ₀ ∅ σ τ) : Subtype D Δ Θ₀ ∅ σ' τ :=
  (SubtypeTF.normPath hD hfull hτp hp hwf (CtxBelow.refl Θ₀) NormIdxOK.empty hτ
    (h.toTransFree hD hwf)).toSubtype

/-- **The ⊥ case** (R18.1): forgettability survives the NORM, given `M`'s full form. -/
theorem Forgettable.normPath (hD : D.WellFormed) (hfull : Subtype D Δ Θ₀ ∅ τc τp)
    (hτp : τp.WellFormed D Δ)
    {σ σ' : Ty} (hp : NormSafePath Θ₀ a τp τc σ σ') (hwf : σ.WellFormed D Δ)
    {Θ : LftCtx} {Α : LftSet} {inside : Bool} (hΘ : CtxBelow Θ₀ Θ) (hΑ : NormIdxOK Θ₀ a Α)
    (h : Forgettable D Δ Θ Α inside σ) : Forgettable D Δ Θ Α inside σ' :=
  (hp.crossing hD hfull hτp (fieldTypesSafe D Θ₀ a) hwf).2 Θ Α inside hΘ hΑ h

/-- Two contexts with the same live lifetimes and constraints up to `Ctx.Le` both ways (e.g.
    `Γ^Ω` and `thaw(Γ)^Ω`, `Env.hctx_le_thaw`) are below each other. -/
theorem CtxBelow.of_le {Θ₀ Θ : LftCtx} (h₁ : Ctx.Le Θ₀ Θ) (h₂ : Ctx.Le Θ Θ₀)
    (hlive : ∀ x ∈ Θ.live, x ∈ Θ₀.live) : CtxBelow Θ₀ Θ :=
  ⟨h₁, hlive, fun _ _ hle => .inr (h₂.lftLe hle)⟩

end Crossing

end BorrowCheck.BC

end
