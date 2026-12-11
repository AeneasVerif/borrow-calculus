module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.NormSpine

/-!
# A generic spine crossing (R27.12 F2; for LOWER)

`NormSpine.lean`'s crossing with the NORM leaf abstracted: a node `u` at a congruence path is
replaced by `u'` (`BC.Ty.SpinePath`), the forbidden lifetimes are any upward-closed `Bad`
(`BC.BadUp`), and the leaf is given by three hypotheses (`hrefl`, `hleafA`, `hleafB`). LOWER
(`LowerCross.lean`) instantiates it. A reserved loan with a current is crossed by
`SubtypeTF.spine_resLoanNode`, under the path's premise `E` on its current: for every
intermediate type `e` that Subtype-ReservedLoan-Left admits at it, some safe `e′` can be re-chosen
(`BC.SpineResRechoice`, `hE`; the rule chooses `e` freely, so the target does not bound it).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- No lifetime of `τ` is bad. -/
def SpineTgtOK (Bad : Option Lifetime → Prop) (τ : Ty) : Prop :=
  ∀ x ∈ τ.lifetimes, ¬ Bad (some x)

/-- No member of `Α` is bad. -/
def SpineIdxOK (Bad : Option Lifetime → Prop) (Α : LftSet) : Prop :=
  ∀ μ ∈ Α, ¬ Bad μ

/-- `Bad` is upward closed in `Θ₀` from live lifetimes, and `∅` is not bad. -/
structure BadUp (Θ₀ : LftCtx) (Bad : Option Lifetime → Prop) : Prop where
  notNone : ¬ Bad none
  up : ∀ (ν : Lifetime) (δ : Option Lifetime), ν ∈ Θ₀.live → Bad (some ν) →
    LftLe Θ₀ (some ν) δ → Bad δ

/-- The congruence path of a generic replacement `u ↦ u'` (as `BC.Ty.NormPath`). -/
inductive Ty.SpinePath (S : Ty → Ty → Ty → Prop) (R : Option Lifetime → Prop)
    (E : Ty → Ty → Ty → Prop) (u u' : Ty) : Ty → Ty → Prop
  | here : Ty.SpinePath S R E u u' u u'
  | keep {σ : Ty} : Ty.SpinePath S R E u u' σ σ
  | box {σ σ' : Ty} : Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.box σ) (.box σ')
  | mutBorrow {β : Option Lifetime} {p σ σ' : Ty} : S σ σ' p →
      Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.mutBorrow β p σ) (.mutBorrow β p σ')
  | tuple {τs : List Ty} {i : Nat} {σ σ' : Ty} : τs[i]? = some σ →
      Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.tuple τs) (.tuple (τs.set i σ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {σ σ' : Ty} :
      υs[k]? = some σ → Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.cons T n τs υs) (.cons T n τs (υs.set k σ'))
  | mutLoan {β : Option Lifetime} {σ σ' : Ty} : Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.mutLoan β σ) (.mutLoan β σ')
  | shrLoan {β : Option Lifetime} {σ σ' : Ty} : R β → Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.shrLoan β σ) (.shrLoan β σ')
  /-- A reserved loan with a current: its promise satisfies `S`, and its promise and current
      satisfy `E` (Subtype-ReservedLoan-Left at it can re-choose a safe intermediate type,
      `SubtypeTF.spinePath`'s `hE`). -/
  | resLoan {α β : Option Lifetime} {τ_p σ σ' τ_f : Ty} : S σ σ' τ_p → E τ_p σ σ' →
      Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.resLoan α τ_p σ β τ_f) (.resLoan α τ_p σ' β τ_f)
  | iteLeft {s : SymbolicId} {σ σ' τ₁ : Ty} : Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.ifThenElse s σ τ₁) (.ifThenElse s σ' τ₁)
  | iteRight {s : SymbolicId} {τ₀ σ σ' : Ty} : Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.ifThenElse s τ₀ σ) (.ifThenElse s τ₀ σ')
  /-- Round m639A: the field `k` of the present variant `n` of a set of variants. -/
  | variants {T : String} {τs : List Ty} {W : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {σ σ' : Ty} :
      Variants.lookup W n = some υs → υs[k]? = some σ → Ty.SpinePath S R E u u' σ σ' →
      Ty.SpinePath S R E u u' (.variants T τs W) (.variants T τs (W.set n (some (υs.set k σ'))))

/-- Proof-only (round m639A): setting a present variant to its own entry changes nothing. -/
theorem Variants.set_lookup_self_m639 {V : List (Option (List Ty))} {n : Nat} {υs : List Ty}
    (h : Variants.lookup V n = some υs) : V.set n (some υs) = V := by
  have h' : V[n]? = some (some υs) := by
    simp only [Variants.lookup, Option.join_eq_some_iff] at h
    exact h
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.mp h'
  rw [← e, List.set_getElem_self]

theorem SpineIdxOK.filterLe {Θ₀ Θ : LftCtx} {Bad : Option Lifetime → Prop} {Α : LftSet}
    (hBad : BadUp Θ₀ Bad) (hΘ : CtxBelow Θ₀ Θ) (h : SpineIdxOK Bad Α) (μ : Option Lifetime) :
    SpineIdxOK Bad (LftSet.filterLe Θ μ Α) := by
  intro ν hν hbad
  obtain ⟨hv, -, δ, hδ, hνδ⟩ := LftSet.mem_filterLe.mp hν
  cases ν with
  | none => exact hv.elim
  | some ν =>
      have hν' : LftLe Θ₀ (some ν) δ := (hΘ.lftLe _ _ hνδ).resolve_left fun hd => by
        cases hd with
        | emptyDead hα_eq => cases hα_eq
        | dead hα_eq hn => cases hα_eq; exact hn hv
      exact h δ hδ (hBad.up ν δ (hΘ.live ν hv) hbad hν')

theorem SpineIdxOK.insert {Bad : Option Lifetime → Prop} {Α : LftSet} {β : Option Lifetime}
    (h : SpineIdxOK Bad Α) (hβ : ¬ Bad β) : SpineIdxOK Bad (insert β Α) := by
  intro μ hμ
  rcases Finset.mem_insert.mp hμ with rfl | hμ
  · exact hβ
  · exact h μ hμ

theorem SpineIdxOK.empty {Bad : Option Lifetime → Prop} : SpineIdxOK Bad ∅ :=
  fun _ h => absurd h (Finset.notMem_empty _)

theorem SpineTgtOK.sub {Bad : Option Lifetime → Prop} {τ τ' : Ty} (h : SpineTgtOK Bad τ)
    (hs : τ'.lifetimes ⊆ τ.lifetimes) : SpineTgtOK Bad τ' :=
  fun x hx => h x (hs hx)

theorem SpineTgtOK.region {Θ₀ : LftCtx} {Bad : Option Lifetime → Prop} (hBad : BadUp Θ₀ Bad)
    {τ : Ty} (h : SpineTgtOK Bad τ) {β : Option Lifetime}
    (hs : ∀ x, β = some x → x ∈ τ.lifetimes) : ¬ Bad β := by
  cases β with
  | none => exact hBad.notNone
  | some x => exact h x (hs x rfl)

section Path

variable {S : Ty → Ty → Ty → Prop} {R : Option Lifetime → Prop}
  {E : Ty → Ty → Ty → Prop} {u u' : Ty}

theorem Ty.SpinePath.replaceIn {σ σ' : Ty} (h : Ty.SpinePath S R E u u' σ σ') :
    Ty.ReplaceIn σ u u' σ' := by
  induction h with
  | here => exact .nil
  | keep => exact .keep
  | box _ ih => exact .box ih
  | mutBorrow _ _ ih => exact .mutBorrow ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ _ ih => exact .shrLoan ih
  | resLoan _ _ _ ih => exact .resLoan ih
  | iteLeft _ ih => exact .iteLeft ih
  | iteRight _ ih => exact .iteRight ih
  | variants hl hget _ ih => exact .variants hl hget ih

/-- The leaf's lifetimes occur in the value, unless the path changes nothing. -/
theorem Ty.SpinePath.lifetimes_sub {σ σ' : Ty} (h : Ty.SpinePath S R E u u' σ σ') :
    σ' = σ ∨ u.lifetimes ⊆ σ.lifetimes := by
  induction h with
  | here => exact .inr subset_rfl
  | keep => exact .inl rfl
  | box _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · exact .inr (by simpa only [Ty.lifetimes] using ih)
  | mutBorrow _ _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (ih.trans Finset.subset_union_right)
  | @tuple τs i σ₀ σ₀' hget _ ih =>
      rcases ih with rfl | ih
      · refine .inl ?_
        obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self]
      · simp only [Ty.lifetimes]
        exact .inr (ih.trans (List.mem_foldl_union_lifetimes (List.mem_of_getElem? hget) _))
  | @cons T n τs υs k σ₀ σ₀' hget _ ih =>
      rcases ih with rfl | ih
      · refine .inl ?_
        obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self]
      · simp only [Ty.lifetimes]
        exact .inr (ih.trans (List.mem_foldl_union_lifetimes (List.mem_of_getElem? hget) _))
  | mutLoan _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (ih.trans Finset.subset_union_right)
  | shrLoan _ _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (ih.trans Finset.subset_union_right)
  | resLoan _ _ _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        refine .inr (ih.trans ?_)
        intro x hx
        simp only [Finset.mem_union]
        tauto
  | iteLeft _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (ih.trans Finset.subset_union_left)
  | iteRight _ ih =>
      rcases ih with rfl | ih
      · exact .inl rfl
      · simp only [Ty.lifetimes]
        exact .inr (ih.trans Finset.subset_union_right)
  | @variants T τs W n υs k σ₀ σ₀' hl hget _ ih =>
      rcases ih with rfl | ih
      · refine .inl ?_
        obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self, Variants.set_lookup_self_m639 hl]
      · exact .inr (ih.trans fun x hx => Ty.mem_lifetimes_variants.mpr
          ⟨_, Variants.lookup_mem hl, _, List.mem_of_getElem? hget, hx⟩)

/-- **The `Refl` case**, from the leaf's own `Refl` case. -/
theorem Ty.SpinePath.refl_case {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ Θ : LftCtx}
    {Bad : Option Lifetime → Prop}
    (hrefl : ∀ Θ, CtxBelow Θ₀ Θ → SpineTgtOK Bad u → ∀ Α, SubtypeTF D Δ Θ Α u' u)
    {σ σ' : Ty} (h : Ty.SpinePath S R E u u' σ σ') (hwf : σ.WellFormed D Δ)
    (hΘ : CtxBelow Θ₀ Θ) (hok : SpineTgtOK Bad σ) {Α : LftSet} : SubtypeTF D Δ Θ Α σ' σ := by
  rcases h.lifetimes_sub with rfl | hsub
  · exact .refl rfl
  · exact SubtypeTF.replaceIn_le h.replaceIn hwf (hrefl Θ hΘ (hok.sub hsub))

/-- **The replaced value is compatible with the old one.** -/
theorem Ty.SpinePath.compat {D : DeclCtx} {Δ : TyVarCtx} (hcu : Compat D u u') {σ σ' : Ty}
    (h : Ty.SpinePath S R E u u' σ σ') (hwf : σ.WellFormed D Δ) : Compat D σ σ' := by
  induction h with
  | here => exact hcu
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
  | @resLoan α β τ_p σ₀ σ₀' τ_f _ _ _ ih =>
      obtain ⟨hpc, hpf, -, hw₀, -⟩ := Ty.WellFormed.resLoan_iff.mp hwf
      have h₁ := ih hw₀
      have hcf : Compat D σ₀ τ_f := .trans (.symm hpc) hpf
      exact .trans (.resLoan rfl hpc hcf (.reflOld rfl))
        (.symm (.resLoan rfl (.trans hpc h₁) (.trans (.symm h₁) hcf) (.symm h₁)))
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
  | @variants T τs W n υs k σ₀ σ₀' hl hget _ ih =>
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      have h₁ := ih (by rw [← e₀]; exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hk)
      have hnV := Variants.lt_length_of_lookup hl
      refine Compat.symm (Compat.variants_of_fields hwf.toL (by simp) fun m ws hm => ?_)
      by_cases hmn : m = n
      · subst hmn
        rw [Variants.lookup_set_self hnV, Option.some.injEq] at hm
        subst hm
        refine ⟨υs, hl, by simp, fun j hj _ => ?_⟩
        have hj' : j < υs.length := by simpa using hj
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          rw [e₀]
          exact h₁.symm
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact .reflOld rfl
      · rw [Variants.lookup_set_ne hmn] at hm
        exact ⟨ws, hm, rfl, fun _ _ _ => .reflOld rfl⟩

end Path

/-! ### The crossing -/

section Crossing

variable {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx} {Bad : Option Lifetime → Prop}
  {E : Ty → Ty → Ty → Prop}

/-- The subtyping half of the crossing at a node, for targets smaller than `m`. -/
def SpineRecA (D : DeclCtx) (Δ : TyVarCtx) (Θ₀ : LftCtx) (Bad : Option Lifetime → Prop)
    (σ σ' : Ty)
    (m : Nat) : Prop :=
  ∀ (Θ : LftCtx) (Α : LftSet) (τ : Ty), sizeOf τ < m → CtxBelow Θ₀ Θ →
    SpineIdxOK Bad Α → SpineTgtOK Bad τ → SubtypeTF D Δ Θ Α σ τ → SubtypeTF D Δ Θ Α σ' τ

/-- The forgettability half of the crossing at a node. -/
def SpineRecB (D : DeclCtx) (Δ : TyVarCtx) (Θ₀ : LftCtx) (Bad : Option Lifetime → Prop)
    (σ σ' : Ty) :
    Prop :=
  ∀ (Θ : LftCtx) (Α : LftSet) (inside : Bool), CtxBelow Θ₀ Θ → SpineIdxOK Bad Α →
    Forgettable D Δ Θ Α inside σ → Forgettable D Δ Θ Α inside σ'

theorem SpineTgtOK.of_region {τ : Ty} {β : Option Lifetime} (hBad : BadUp Θ₀ Bad)
    (h : SpineTgtOK Bad τ) (hs : LftVar.freeLifetimes (β : Option LftVar) ⊆ τ.lifetimes) :
    ¬ Bad β :=
  h.region hBad fun x hx => by subst hx; exact hs mem_freeLifetimes_some

theorem sizeOf_optLftVar_pos' (o : Option LftVar) : 0 < sizeOf o := by
  cases o with
  | none => simp
  | some x =>
      simp only [Option.some.sizeOf_spec]
      omega

/-! The target-side rules (Subtype-MutableLoan-Right / -RightForget, SharedLoan-Right,
ReservedLoan-Right, ReservedBorrow-Right, Bot) keep the source and shrink the target, or reach
forgettability. -/

theorem SubtypeTF.spine_mutLoanRight {σ σ' τ' : Ty} {α : Option Lifetime} {Θ : LftCtx}
    {Α : LftSet} (hrec : SpineRecA D Δ Θ₀ Bad σ σ' (sizeOf (Ty.mutLoan α τ')))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (hτ : SpineTgtOK Bad (.mutLoan α τ'))
    (h : SubtypeTF D Δ Θ Α σ τ') : SubtypeTF D Δ Θ Α σ' (.mutLoan α τ') :=
  .mutLoanRight rfl rfl (hrec Θ Α τ' (by simp only [Ty.mutLoan.sizeOf_spec]; omega) hΘ hΑ
    (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) h)

theorem SubtypeTF.spine_mutLoanRightForget {σ σ' τ' : Ty} {α : Option Lifetime}
    {Θ : LftCtx} {Α : LftSet} (hrec : SpineRecA D Δ Θ₀ Bad σ σ' (sizeOf (Ty.mutLoan α τ')))
    (hB : SpineRecB D Δ Θ₀ Bad σ σ') (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α)
    (hτ : SpineTgtOK Bad (.mutLoan α τ')) (h : SubtypeTF D Δ (Θ.killOpt α) Α σ τ')
    (hf : Forgettable D Δ Θ Α true σ) : SubtypeTF D Δ Θ Α σ' (.mutLoan α τ') :=
  .mutLoanRightForget rfl rfl
    (hrec (Θ.killOpt α) Α τ' (by simp only [Ty.mutLoan.sizeOf_spec]; omega) (hΘ.kill α) hΑ
      (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) h)
    (hB Θ Α true hΘ hΑ hf)

theorem SubtypeTF.spine_shrLoanRight (hBad : BadUp Θ₀ Bad) {σ σ' τ' : Ty} {α : Option Lifetime}
    {Θ : LftCtx}
    {Α : LftSet} (hrec : SpineRecA D Δ Θ₀ Bad σ σ' (sizeOf (Ty.shrLoan α τ')))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (hτ : SpineTgtOK Bad (.shrLoan α τ'))
    (h : SubtypeTF D Δ Θ (insert α Α) σ τ') : SubtypeTF D Δ Θ Α σ' (.shrLoan α τ') :=
  .shrLoanRight rfl rfl (hrec Θ (insert α Α) τ' (by simp only [Ty.shrLoan.sizeOf_spec]; omega)
    hΘ (hΑ.insert (hτ.of_region hBad (by simp only [Ty.lifetimes]; exact Finset.subset_union_left)))
    (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) h)

theorem SubtypeTF.spine_resLoanRight {σ σ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
    {Θ : LftCtx} {Α : LftSet}
    (hrec : SpineRecA D Δ Θ₀ Bad σ σ' (sizeOf (Ty.resLoan α τ_p τ_c β τ_f)))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α)
    (hτ : SpineTgtOK Bad (.resLoan α τ_p τ_c β τ_f)) (hd : LftDead Θ α)
    (hc₁ : Compat D τ_p τ_c) (hc₂ : Compat D τ_c τ_f)
    (h : SubtypeTF D Δ Θ Α σ (.mutLoan β τ_f)) (hw₁ : τ_p.WellFormed D Δ)
    (hw₂ : τ_c.WellFormed D Δ) : SubtypeTF D Δ Θ Α σ' (.resLoan α τ_p τ_c β τ_f) :=
  .resLoanRight rfl hd hc₁ hc₂ (hrec Θ Α _
    (by
      have := sizeOf_optLftVar_pos' (α : Option LftVar)
      simp only [Ty.resLoan.sizeOf_spec, Ty.mutLoan.sizeOf_spec]; omega) hΘ hΑ
    (hτ.sub (by
      simp only [Ty.lifetimes]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto)) h) hw₁ hw₂

theorem SubtypeTF.spine_resBorrowRight {σ σ' τ_p τ_f : Ty} {α β : Option Lifetime}
    {Θ : LftCtx} {Α : LftSet}
    (hrec : SpineRecA D Δ Θ₀ Bad σ σ' (sizeOf (Ty.resBorrow α τ_p β τ_f)))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α)
    (hτ : SpineTgtOK Bad (.resBorrow α τ_p β τ_f))
    (h : SubtypeTF D Δ Θ Α σ (.mutBorrow β τ_f τ_p)) (hw : τ_f.WellFormed D Δ) :
    SubtypeTF D Δ Θ Α σ' (.resBorrow α τ_p β τ_f) := by
  have hs : sizeOf (Ty.mutBorrow (β : Option LftVar) τ_f τ_p) <
      sizeOf (Ty.resBorrow (α : Option LftVar) τ_p β τ_f) := by
    simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec]
    have := sizeOf_optLftVar_pos' (α : Option LftVar)
    omega
  refine .resBorrowRight rfl (hrec Θ Α _ hs hΘ hΑ (hτ.sub ?_) h) hw
  simp only [Ty.lifetimes]
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  tauto

theorem SubtypeTF.spine_bot {σ σ' τ_b : Ty} {Θ : LftCtx} {Α : LftSet}
    (hB : SpineRecB D Δ Θ₀ Bad σ σ') (hcomp : Compat D σ σ') (hΘ : CtxBelow Θ₀ Θ)
    (hΑ : SpineIdxOK Bad Α) (hf : Forgettable D Δ Θ Α false σ) (hc : Compat D τ_b σ)
    (hw : τ_b.WellFormed D Δ) : SubtypeTF D Δ Θ Α σ' (.bot τ_b) :=
  .bot rfl rfl (hB Θ Α false hΘ hΑ hf) (.trans hc hcomp) hw

/-- The crossing at Subtype-MutableBorrow-Dead-Right. -/
theorem SubtypeTF.spine_mutBorrowDeadRight {σ σ' τ τ_p τ_c : Ty} {Θ : LftCtx} {Α : LftSet}
    {α : Option Lifetime} (hB : SpineRecB D Δ Θ₀ Bad σ σ') (hcomp : Compat D σ σ')
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (h1 : τ = .mutBorrow α τ_p τ_c)
    (hd : LftDead Θ α) (hf : Forgettable D Δ Θ Α false σ) (hpc : Compat D τ_p τ_c)
    (hc : Compat D σ (.mutBorrow α τ_p τ_c)) : SubtypeTF D Δ Θ Α σ' τ :=
  .mutBorrowDeadRight h1 hd (hB Θ Α false hΘ hΑ hf) hpc (.trans (.symm hcomp) hc)

/-- The crossing at Subtype-SharedBorrow-Dead-Right. -/
theorem SubtypeTF.spine_shrBorrowDeadRight {σ σ' τ τ_s : Ty} {Θ : LftCtx} {Α : LftSet}
    {α : Option Lifetime} (hB : SpineRecB D Δ Θ₀ Bad σ σ') (hcomp : Compat D σ σ')
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (h1 : τ = .shrBorrow α τ_s)
    (hd : LftDead Θ α) (hf : Forgettable D Δ Θ Α false σ)
    (hc : Compat D σ (.shrBorrow α τ_s)) : SubtypeTF D Δ Θ Α σ' τ :=
  .shrBorrowDeadRight h1 hd (hB Θ Α false hΘ hΑ hf) (.trans (.symm hcomp) hc)


/-- `S`, `R` of a crossing for `Bad`: the crossed promises and shared-loan regions are safe. -/
abbrev SpineSafePath (Bad : Option Lifetime → Prop) (E : Ty → Ty → Ty → Prop)
    (u u' : Ty) : Ty → Ty → Prop :=
  Ty.SpinePath (fun _ _ p => SpineTgtOK Bad p) (fun β => ¬ Bad β) E u u'

/-- **Instantiated field types introduce no lifetime**, for any `Bad`. -/
theorem spineFieldTypesSafe (D : DeclCtx) (Bad : Option Lifetime → Prop) :
    ∀ (T : String) (T_d : TypeDecl) (n : Nat) (αs' : List (Option Lifetime))
      (τs' τf : List Ty) (k : Nat) (τ : Ty), D.HasTypeDecl T T_d →
      SpineTgtOK Bad (.adt T (αs'.map LftVar.ofOpt) τs') → T_d.fieldTypes n αs' τs' = τf →
      τf[k]? = some τ → SpineTgtOK Bad τ := by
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

/-- **Re-choice of the intermediate type of Subtype-ReservedLoan-Left** at a reserved loan with
    promise `τ_p` and current `σ₀`: every intermediate type `e` admitted by the rule in a context
    below `Θ₀` can be replaced by a safe one (`SpineTgtOK Bad`). The rule chooses `e` freely, so
    the target does not bound it. -/
def SpineResRechoice (D : DeclCtx) (Δ : TyVarCtx) (Θ₀ : LftCtx) (Bad : Option Lifetime → Prop)
    (τ_p σ₀ : Ty) : Prop :=
  ∀ (Θ : LftCtx) (Α : LftSet) (e : Ty), CtxBelow Θ₀ Θ → Subtype D Δ Θ Α σ₀ e →
    Compat D σ₀ e → Forgettable D Δ Θ ∅ false (.mutBorrow none τ_p e) →
    ∃ e', SpineTgtOK Bad e' ∧ Subtype D Δ Θ Α σ₀ e' ∧ Compat D σ₀ e' ∧
      Forgettable D Δ Θ ∅ false (.mutBorrow none τ_p e')

/-- The re-choice is trivial when every admitted intermediate type is safe. -/
theorem SpineResRechoice.of_safe {τ_p σ₀ : Ty}
    (h : ∀ (Θ : LftCtx) (Α : LftSet) (e : Ty), CtxBelow Θ₀ Θ → Subtype D Δ Θ Α σ₀ e →
      Forgettable D Δ Θ ∅ false (.mutBorrow none τ_p e) → SpineTgtOK Bad e) :
    SpineResRechoice D Δ Θ₀ Bad τ_p σ₀ :=
  fun Θ Α e hΘ hsub hce hf => ⟨e, h Θ Α e hΘ hsub hf, hsub, hce, hf⟩

/-- **The re-choice `e := τ_p`**: the promise is safe and `&∅ mut (τ_p | τ_p)` is forgettable in
    every context below `Θ₀`. The admitted `e` gives `σ₀ ≤ e ≤ τ_p` (Forgettable-MutableBorrow). -/
theorem SpineResRechoice.of_promise (hD : D.WellFormed) {τ_p σ₀ : Ty}
    (hwp : τ_p.WellFormed D Δ) (hpc : Compat D τ_p σ₀) (hτp : SpineTgtOK Bad τ_p)
    (hF : ∀ Θ, CtxBelow Θ₀ Θ → Forgettable D Δ Θ ∅ false (.mutBorrow none τ_p τ_p)) :
    SpineResRechoice D Δ Θ₀ Bad τ_p σ₀ := by
  intro Θ Α e hΘ hsub hce hf
  have hpe : Compat D τ_p e := .trans hpc hce
  have hwm : (Ty.mutBorrow none τ_p e).WellFormed D Δ :=
    Ty.WellFormed.mutBorrow_iff.mpr ⟨hpe, hwp, hpe.wf_fwd hD hwp, by simp [LftVar.ClosedIn]⟩
  obtain ⟨hep, -⟩ := Forgettable.mutBorrow_inv (β := none) hD hwm hf
  exact ⟨τ_p, hτp, hsub.trans (hep.mono_alpha (Finset.empty_subset _)), .symm hpc, hF Θ hΘ⟩

/-- `SpineResRechoice.of_promise` with its premise reduced to Forgettable-MutableBorrow: the
    promise is forgettable inside a borrow. -/
theorem SpineResRechoice.of_promiseInside (hD : D.WellFormed) {τ_p σ₀ : Ty}
    (hwp : τ_p.WellFormed D Δ) (hpc : Compat D τ_p σ₀) (hτp : SpineTgtOK Bad τ_p)
    (hF : ∀ Θ, CtxBelow Θ₀ Θ →
      Forgettable D Δ Θ (LftSet.filterLe Θ (LftVar.toFree? (none : Option LftVar)) ∅) true τ_p) :
    SpineResRechoice D Δ Θ₀ Bad τ_p σ₀ :=
  SpineResRechoice.of_promise hD hwp hpc hτp fun Θ hΘ => .mutBorrow rfl (.reflOld rfl) (hF Θ hΘ)

/-- **The crossing at a reserved loan with a current** (node lemma). -/
theorem SubtypeTF.spine_resLoanNode (hD : D.WellFormed) (hBad : BadUp Θ₀ Bad)
    {α β : Option Lifetime} {τ_p τ_f σ₀ σ₀' : Ty}
    (hwf : (Ty.resLoan α τ_p σ₀ β τ_f).WellFormed D Δ)
    (ihA : ∀ m, SpineRecA D Δ Θ₀ Bad σ₀ σ₀' m) (ihB : SpineRecB D Δ Θ₀ Bad σ₀ σ₀')
    (hcomp₀ : Compat D σ₀ σ₀')
    (hcomp : Compat D (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f))
    (hrefl : ∀ Θ Α, CtxBelow Θ₀ Θ → SpineTgtOK Bad (.resLoan α τ_p σ₀ β τ_f) →
      SubtypeTF D Δ Θ Α (.resLoan α τ_p σ₀' β τ_f) (.resLoan α τ_p σ₀ β τ_f))
    (hτp : SpineTgtOK Bad τ_p) (hE : SpineResRechoice D Δ Θ₀ Bad τ_p σ₀) :
    (∀ m, SpineRecA D Δ Θ₀ Bad (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) m) ∧
      SpineRecB D Δ Θ₀ Bad (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) := by
  obtain ⟨-, -, -, hw₀, -⟩ := Ty.WellFormed.resLoan_iff.mp hwf
  have hB : SpineRecB D Δ Θ₀ Bad (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) := by
    intro Θ Α inside hΘ hΑ hf
    have hh := hf.forgetHead hD hwf
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    obtain ⟨⟨hsub, hfc⟩, hcond, hff, -⟩ := hh
    exact .resLoan rfl
      (.mutBorrow rfl
        (ihA (sizeOf τ_p + 1) (Θ.killOpt α) ∅ τ_p (Nat.lt_succ_self _) (hΘ.kill α) .empty hτp
          (hsub.toTransFree hD hw₀)).toSubtype
        (ihB _ _ true hΘ (SpineIdxOK.filterLe hBad hΘ hΑ α) hfc))
      (.mutLoan rfl hff hcond)
  refine ⟨fun m => ?_, hB⟩
  induction m with
  | zero => intro _ _ _ hlt; omega
  | succ m ihm =>
    intro Θ Α τ hlt hΘ hΑ hτ h
    have hrec : SpineRecA D Δ Θ₀ Bad (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f)
        (sizeOf τ) :=
      fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
    cases h with
    | refl he =>
        subst he
        exact hrefl Θ Α hΘ hτ
    | resLoan h0 h1 hge hle hp hc hf hwp =>
        simp only [Ty.resLoan.injEq] at h0
        obtain ⟨e0, rfl, rfl, e1, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        have e1' := congrArg LftVar.toFree? e1
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0' e1'
        subst e0' e1' h1
        exact .resLoan rfl rfl hge hle hp
          (ihA _ Θ _ _ (Nat.lt_succ_self _) hΘ (SpineIdxOK.filterLe hBad hΘ hΑ _)
            (hτ.sub (by
              simp only [Ty.lifetimes]
              intro x hx
              simp only [Finset.mem_union] at hx ⊢
              tauto)) hc) hf hwp
    | resLoanLeft h0 hc₁ hc₂ hsub hce hforg hml hwp =>
        simp only [Ty.resLoan.injEq] at h0
        obtain ⟨e0, rfl, rfl, e1, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        have e1' := congrArg LftVar.toFree? e1
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0' e1'
        subst e0' e1'
        rename_i e
        obtain ⟨e', he', hsub', hce', hforg'⟩ := hE Θ _ e hΘ hsub hce hforg
        exact .resLoanLeft rfl (.trans hc₁ hcomp₀) (.trans (.symm hcomp₀) hc₂)
          (ihA (sizeOf e' + 1) Θ _ e' (Nat.lt_succ_self _) hΘ (SpineIdxOK.filterLe hBad hΘ hΑ _)
            he' (hsub'.toTransFree hD hw₀)).toSubtype
          (.trans (.symm hcomp₀) hce') hforg' hml hwp
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h0 h1
        exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        subst h1
        exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
    | resBorrowRight h1 hsub hw =>
        subst h1
        exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
    | bot h0 h1 hf hc hw =>
        subst h0 h1
        exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
    | mutBorrowDeadRight h1 hd hf hpc hc =>
        exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
    | shrBorrowDeadRight h1 hd hf hc =>
        exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
    | _ => simp only [reduceCtorEq] at *

/-- **The crossing, both halves, by induction on the path**, for a generic leaf. -/
theorem Ty.SpinePath.crossing (hD : D.WellFormed) (hBad : BadUp Θ₀ Bad)
    {u u' : Ty} (hcu : Compat D u u')
    (hrefl : ∀ Θ, CtxBelow Θ₀ Θ → SpineTgtOK Bad u → ∀ Α, SubtypeTF D Δ Θ Α u' u)
    (hleafB : SpineRecB D Δ Θ₀ Bad u u')
    (hleafA : ∀ (Θ : LftCtx) (Α : LftSet) (τ : Ty), SpineRecA D Δ Θ₀ Bad u u' (sizeOf τ) →
      CtxBelow Θ₀ Θ → SpineIdxOK Bad Α → SpineTgtOK Bad τ → SubtypeTF D Δ Θ Α u τ →
      SubtypeTF D Δ Θ Α u' τ)
    (hE : ∀ τ_p σ₀ σ₀', E τ_p σ₀ σ₀' → SpineResRechoice D Δ Θ₀ Bad τ_p σ₀)
    {σ σ' : Ty} (hp : SpineSafePath Bad E u u' σ σ') :
    σ.WellFormed D Δ → (∀ m, SpineRecA D Δ Θ₀ Bad σ σ' m) ∧ SpineRecB D Δ Θ₀ Bad σ σ' := by
  induction hp with
  | keep => exact fun _ => ⟨fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  | here =>
      intro _
      refine ⟨fun m => ?_, hleafB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        exact hleafA Θ Α τ (fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)) hΘ hΑ hτ h
  | @box σ₀ σ₀' hp₀ ih =>
      intro hwf
      have hw₀ := Ty.WellFormed.box_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.box hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.box σ₀) (.box σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .box rfl (ihB Θ Α true hΘ hΑ hh)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : SpineRecA D Δ Θ₀ Bad (.box σ₀) (.box σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.box hp₀) hwf hΘ hτ
        | box h0 h1 hsub =>
            cases h0
            subst h1
            exact .box rfl rfl (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
              (hτ.sub (by simp only [Ty.lifetimes]; exact subset_rfl)) hsub)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @mutBorrow β p σ₀ σ₀' hS hp₀ ih =>
      intro hwf
      obtain ⟨-, -, hw₀, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.mutBorrow hS hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.mutBorrow β p σ₀) (.mutBorrow β p σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        obtain ⟨hsub, hfc⟩ := hf.mutBorrow_inv hD hwf
        exact .mutBorrow rfl
          (ihA _ (Θ.killOpt β) ∅ p (Nat.lt_succ_self _) (hΘ.kill β) .empty hS
            (hsub.toTransFree hD hw₀)).toSubtype
          (ihB _ _ true hΘ (SpineIdxOK.filterLe hBad hΘ hΑ β) hfc)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : SpineRecA D Δ Θ₀ Bad (.mutBorrow β p σ₀) (.mutBorrow β p σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.mutBorrow hS hp₀) hwf hΘ hτ
        | mutBorrow h0 h1 hge hp' hc hwfp =>
            simp only [Ty.mutBorrow.injEq] at h0
            obtain ⟨e0, rfl, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .mutBorrow rfl rfl hge hp'
              (ihA _ Θ _ _ (Nat.lt_succ_self _) hΘ (SpineIdxOK.filterLe hBad hΘ hΑ _)
                (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) hc) hwfp
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @tuple τs i σ₀ σ₀' hget hp₀ ih =>
      intro hwf
      have hw₀ := Ty.WellFormed.tuple_iff.mp hwf σ₀ (List.mem_of_getElem? hget)
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.tuple hget hp₀).compat hcu hwf
      have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : τs[i] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
      have hB : SpineRecB D Δ Θ₀ Bad (.tuple τs) (.tuple (τs.set i σ₀')) := by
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
        have hrec : SpineRecA D Δ Θ₀ Bad (.tuple τs) (.tuple (τs.set i σ₀')) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.tuple hget hp₀) hwf hΘ hτ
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
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k σ₀ σ₀' hget hp₀ ih =>
      intro hwf
      obtain ⟨-, ⟨T_d, hT, hτd, hn, hlenυd, -⟩, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hw₀ := hwfυs σ₀ (List.mem_of_getElem? hget)
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.cons hget hp₀).compat hcu hwf
      have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : υs[k] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
      have hB : SpineRecB D Δ Θ₀ Bad (.cons T n τs υs) (.cons T n τs (υs.set k σ₀')) := by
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
        have hrec : SpineRecA D Δ Θ₀ Bad (.cons T n τs υs) (.cons T n τs (υs.set k σ₀')) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.cons hget hp₀) hwf hΘ hτ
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
            /- round m639A: Subtype-Cons-Variants (as Subtype-Cons) -/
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
                (spineFieldTypesSafe D Bad _ _ _ _ _ _ j _ hT' hτ hτf (List.getElem?_eq_getElem _)) h₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @variants T τs W n υs k σ₀ σ₀' hl hget hp₀ ih =>
      /- round m639A: a field of a present variant of a set of variants -/
      intro hwf
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      have hw₀ : σ₀.WellFormed D Δ := by
        rw [← e₀]
        exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hk
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.variants hl hget hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.variants T τs W)
          (.variants T τs (W.set n (some (υs.set k σ₀')))) := by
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
        have hrec : SpineRecA D Δ Θ₀ Bad (.variants T τs W)
            (.variants T τs (W.set n (some (υs.set k σ₀')))) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        have hstep : ((∃ T' τs' V', τ = .variants T' τs' V') ∨
            (∃ T' αs' τs', τ = .adt T' αs' τs') ∨ ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
            SubtypeTF D Δ Θ Α (.variants T τs (W.set n (some (υs.set k σ₀')))) τ := by
          intro hstr
          obtain ⟨τ₀, hc, -, hvs, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hget
          exact hreb _ (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ (hτ.sub (Ty.VariantsFieldStep_m638.lifetimes_subset hvs)) hc)
        cases h with
        | refl he =>
            subst he
            exact hstep (.inl ⟨_, _, _, rfl⟩)
        | variants _ h1 => exact hstep (.inl ⟨_, _, _, h1⟩)
        | variantsAdt _ h1 => exact hstep (.inr (.inl ⟨_, _, _, h1⟩))
        | variantsCons _ h1 => exact hstep (.inr (.inr ⟨_, _, _, _, h1⟩))
        | variantsStruct _ h1 => exact hstep (.inr (.inr ⟨_, _, _, _, h1⟩))
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @mutLoan β σ₀ σ₀' hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.mutLoan_iff.mp hwf).1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.mutLoan (β := β) hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.mutLoan β σ₀) (.mutLoan β σ₀') := by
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
        have hrec : SpineRecA D Δ Θ₀ Bad (.mutLoan β σ₀) (.mutLoan β σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.mutLoan hp₀) hwf hΘ hτ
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
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @shrLoan β σ₀ σ₀' hR hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.shrLoan_iff.mp hwf).1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.shrLoan hR hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.shrLoan β σ₀) (.shrLoan β σ₀') := by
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
        have hrec : SpineRecA D Δ Θ₀ Bad (.shrLoan β σ₀) (.shrLoan β σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.shrLoan hR hp₀) hwf hΘ hτ
        | shrLoan h0 h1 hle hsub =>
            simp only [Ty.shrLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .shrLoan rfl rfl hle (ihA _ Θ _ _ (Nat.lt_succ_self _) hΘ
              (hΑ.insert (hτ.of_region hBad (by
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
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @resLoan α β τ_p σ₀ σ₀' τ_f hS hE₀ hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      exact SubtypeTF.spine_resLoanNode hD hBad hwf ihA ihB (hp₀.compat hcu hw₀)
        ((Ty.SpinePath.resLoan hS hE₀ hp₀).compat hcu hwf)
        (fun Θ _ hΘ hτ => Ty.SpinePath.refl_case hrefl (.resLoan hS hE₀ hp₀) hwf hΘ hτ)
        hS (hE τ_p σ₀ σ₀' hE₀)
  | @iteLeft s σ₀ σ₀' τ₁ hp₀ ih =>
      intro hwf
      obtain ⟨-, hw₀, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.iteLeft (s := s) (τ₁ := τ₁) hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.ifThenElse s σ₀ τ₁) (.ifThenElse s σ₀' τ₁) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .ifThenElse rfl (ihB Θ Α inside hΘ hΑ hh.1) hh.2
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : SpineRecA D Δ Θ₀ Bad (.ifThenElse s σ₀ τ₁) (.ifThenElse s σ₀' τ₁) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.iteLeft hp₀) hwf hΘ hτ
        | ifThenElse h0 h1 hs0 hs1 =>
            simp only [Ty.ifThenElse.injEq] at h0
            obtain ⟨rfl, rfl, rfl⟩ := h0
            subst h1
            exact .ifThenElse rfl rfl (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
              (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_left)) hs0) hs1
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @iteRight s τ₀ σ₀ σ₀' hp₀ ih =>
      intro hwf
      obtain ⟨-, -, hw₀⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.iteRight (s := s) (τ₀ := τ₀) hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.ifThenElse s τ₀ σ₀) (.ifThenElse s τ₀ σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .ifThenElse rfl hh.1 (ihB Θ Α inside hΘ hΑ hh.2)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hτ h
        have hrec : SpineRecA D Δ Θ₀ Bad (.ifThenElse s τ₀ σ₀) (.ifThenElse s τ₀ σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_case hrefl (.iteRight hp₀) hwf hΘ hτ
        | ifThenElse h0 h1 hs0 hs1 =>
            simp only [Ty.ifThenElse.injEq] at h0
            obtain ⟨rfl, rfl, rfl⟩ := h0
            subst h1
            exact .ifThenElse rfl rfl hs0 (ihA _ Θ Α _ (Nat.lt_succ_self _) hΘ hΑ
              (hτ.sub (by simp only [Ty.lifetimes]; exact Finset.subset_union_right)) hs1)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spine_shrLoanRight hBad hrec hΘ hΑ hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *



/-- **The generic crossing (trans-free form).** -/
theorem SubtypeTF.spinePath (hD : D.WellFormed) (hBad : BadUp Θ₀ Bad) {u u' : Ty}
    (hcu : Compat D u u')
    (hrefl : ∀ Θ, CtxBelow Θ₀ Θ → SpineTgtOK Bad u → ∀ Α, SubtypeTF D Δ Θ Α u' u)
    (hleafB : SpineRecB D Δ Θ₀ Bad u u')
    (hleafA : ∀ (Θ : LftCtx) (Α : LftSet) (τ : Ty), SpineRecA D Δ Θ₀ Bad u u' (sizeOf τ) →
      CtxBelow Θ₀ Θ → SpineIdxOK Bad Α → SpineTgtOK Bad τ → SubtypeTF D Δ Θ Α u τ →
      SubtypeTF D Δ Θ Α u' τ)
    (hE : ∀ τ_p σ₀ σ₀', E τ_p σ₀ σ₀' → SpineResRechoice D Δ Θ₀ Bad τ_p σ₀)
    {σ σ' : Ty} (hp : SpineSafePath Bad E u u' σ σ') (hwf : σ.WellFormed D Δ)
    {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α)
    (hτ : SpineTgtOK Bad τ) (h : SubtypeTF D Δ Θ Α σ τ) : SubtypeTF D Δ Θ Α σ' τ :=
  (hp.crossing hD hBad hcu hrefl hleafB hleafA hE hwf).1 (sizeOf τ + 1) Θ Α τ
    (Nat.lt_succ_self _) hΘ hΑ hτ h

end Crossing

end BorrowCheck.BC

end
