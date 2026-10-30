/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.HasTypeSubst — LLBC^α positional typing (`HasTypeY`) and
  forgettability (`ForgettableU`) along a lifetime substitution `σ`, given the transport of the
  extended subtyping and forgettability premises (`ExtTransport`): an injective renaming
  (through a permutation, `BC.ExtSubtype.substLifetimes`) or a collapse fixing the hidden
  lifetimes (`BC.ExtSubtype.substFix`). `σ` must identify no lifetime with a hidden one of
  the value (`LftIsoOn`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExtSubstFix
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

namespace SubstHT

/-- Renaming commutes with the embedding of a list of LLBCα lifetimes. -/
theorem listOfOpt_map_rename (σ : Lifetime → Lifetime) (l : List (Option Lifetime)) :
    (l.map (Option.map σ)).flatMap (fun a => [BC.LftVar.ofOpt a]) =
      (l.flatMap fun a => [BC.LftVar.ofOpt a]).map (Option.map (BC.LftVar.rename σ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

/-- `listOfOpt_map_rename`, in the bind form of the list coercion. -/
theorem listBindOfOpt_map_rename (σ : Lifetime → Lifetime) (l : List (Option Lifetime)) :
    (l.map (Option.map σ) >>= fun a => pure (BC.LftVar.ofOpt a)) =
      (l >>= fun a => pure (BC.LftVar.ofOpt a)).map (Option.map (BC.LftVar.rename σ)) :=
  listOfOpt_map_rename σ l

/-- The renaming of an embedded LLBCα lifetime, in the bind form of the coercion. -/
theorem bindFree_map_rename (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    (a.map σ >>= fun x => pure (BC.LftVar.free x)) =
      (a >>= fun x => pure (BC.LftVar.free x)).map (BC.LftVar.rename σ) := by
  cases a with
  | none => rfl
  | some a => rfl

/-- The renaming of a list of embedded LLBCα lifetimes. -/
theorem map_rename_map_ofOpt (σ : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename σ)) =
      (αs.map (Option.map σ)).map BC.LftVar.ofOpt := by
  simp only [List.map_map, Function.comp_def, BC.LftVar.map_rename_ofOpt]

attribute [local simp] map_rename_map_ofOpt

theorem latestFuture_substLifetimes
    (σ : Lifetime → Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture (τ_f.substLifetimes σ)
        (τs.map (BC.Value.substLifetimes σ)) =
      (latestFuture τ_f τs).substLifetimes σ := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simpa [latestFuture] using ih τ

theorem ToBC.substLifetimes
    {v : Value} {τ : BC.Value} (σ : Lifetime → Lifetime)
    (h : v.toBC = τ) :
    (v.substLifetimes σ).toBC = τ.substLifetimes σ := by
  subst τ
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | ifThenElse s b inner τ_i_0 τ =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl
          cases b with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, Bool.false_eq_true,
                if_false, BC.Value.substLifetimes, hi]
          | true =>
              simp only [Value.substLifetimes,
                  Value.toBC, if_true, BC.Value.substLifetimes, hi]
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          cases res with
          | false =>
              cases vis with
              | false => simp only [Value.substLifetimes,
                      Value.toBC, latestFuture_substLifetimes]
              | true =>
                  simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                      BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                    latestFuture_substLifetimes]
          | true =>
              have hc := ih (sizeOf c) (by simp at hsize; omega) rfl
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, hc]
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | ghost inner ηs =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl
          simp only [Value.substLifetimes, Value.toBC, hi]
      | activatedResLoan | activatedResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | cyclicResLoan vis =>
          cases vis with
          | false | true =>
              simp only [Value.substLifetimes,
                  BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes, Option.map_some]
      | cyclicResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, latestFuture_substLifetimes]
      | lit q lv =>
          cases q with
          | none =>
              cases lv with
              | mk transparent lit =>
                  cases transparent with
                  | false | true =>
                      simp [Value.substLifetimes,
                          Value.toBC, Literal.toBC,
                        BC.Value.substLifetimes]
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases lv with
              | mk transparent lit =>
                  cases vis with
                  | false =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimes,
                              Value.toBC, Literal.toBC,
                            BC.Value.substLifetimes]
                  | true =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimes,
                              Value.toBC, Literal.toBC,
                            BC.Value.substLifetimes]
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.substLifetimes, Value.toBC]
      | var name inner =>
          simp only [Value.substLifetimes,
              Value.toBC, BC.Value.substLifetimes]
      | tuple vs =>
          simp only [Value.substLifetimes,
              Value.toBC, BC.Value.substLifetimes,
            BC.Value.tuple.injEq, List.map_map]
          apply List.map_congr_left
          intro inner hmem
          exact ih (sizeOf inner) (by
            have hlt := List.sizeOf_lt_of_mem hmem
            simp only [Value.tuple.sizeOf_spec] at hsize
            omega) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                Option.map_some, latestFuture_substLifetimes]
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, hi]
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes,
                  Value.toBC, latestFuture_substLifetimes]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes,
                latestFuture_substLifetimes]
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.substLifetimes,
              BC.LftVar.rename, Value.toBC, BC.Value.substLifetimes,
            Option.map_some, latestFuture_substLifetimes]
      | fakeMutLoan α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, hi]
      | shrLoan vis ℓ α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) rfl
          cases vis with
          | false => simp only [Value.substLifetimes,
                  Value.toBC, hi]
          | true => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes, hi]
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BC.Value.substLifetimes]
      | box inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimes,
              Value.toBC, BC.Value.substLifetimes, hi]
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              cases αs with
              | none =>
                  simp only [Value.substLifetimes,
                      Option.map_none, Value.toBC,
                    BC.Value.substLifetimes, List.map_nil]
              | some lfts =>
                  simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes,
                    listOfOpt_map_rename]
          | true =>
              simp only [Value.substLifetimes,
                  Value.toBC, BC.Value.substLifetimes,
                BC.Value.cons.injEq, true_and, List.map_map]
              apply List.map_congr_left
              intro inner hmem
              exact ih (sizeOf inner) (by
                have hlt := List.sizeOf_lt_of_mem hmem
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) rfl
      | bot inner τ =>
          cases inner with
          | none => simp only [Value.substLifetimes,
                Value.toBC, BC.Value.substLifetimes]
          | some inner => simp only [Value.substLifetimes,
                Value.toBC, BC.Value.substLifetimes]

theorem foldl_union_image {σ : Lifetime → Lifetime} (f g : Value → Finset Lifetime) :
    ∀ (vs : List Value) (acc : Finset Lifetime), (∀ w ∈ vs, f w = (g w).image σ) →
      vs.foldl (fun a w => a ∪ f w) (acc.image σ) =
        (vs.foldl (fun a w => a ∪ g w) acc).image σ
  | [], _, _ => rfl
  | w :: ws, acc, h => by
    simp only [List.foldl_cons]
    rw [h w List.mem_cons_self, ← Finset.image_union]
    exact foldl_union_image f g ws _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem foldl_add_map {σ : Lifetime → Lifetime} (f g : Value → Multiset Lifetime) :
    ∀ (vs : List Value) (acc : Multiset Lifetime), (∀ w ∈ vs, f w = (g w).map σ) →
      vs.foldl (fun a w => a + f w) (acc.map σ) = (vs.foldl (fun a w => a + g w) acc).map σ
  | [], _, _ => rfl
  | w :: ws, acc, h => by
    simp only [List.foldl_cons]
    rw [h w List.mem_cons_self, ← Multiset.map_add]
    exact foldl_add_map f g ws _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- Renaming the lifetimes of a value renames its hidden ADT lifetimes. -/
theorem Value.hiddenAdt_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).hiddenAdt = v.hiddenAdt.image σ
  | .lit _ _ => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .var _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .tuple vs => by
    simp only [Value.substLifetimes, Value.hiddenAdt, List.foldl_map]
    rw [← Finset.image_empty σ]
    exact foldl_union_image _ _ vs ∅ (fun w hw => Value.hiddenAdt_substLifetimes σ w)
  | .mutLoan .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .mutBorrow _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .deadMutBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .cyclicMutLoan .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .virtualMutLoan _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .fakeMutLoan _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .shrLoan _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .shrBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .deadShrBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .resBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .activatedResBorrow _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .cyclicResBorrow .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .activatedResLoan _ _ _ _ _ v _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .box v => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .adt _ _ _ _ _ vs ηs => by
    simp only [Value.substLifetimes, Value.hiddenAdt, List.foldl_map]
    have h := foldl_union_image (σ := σ) (fun w => (w.substLifetimes σ).hiddenAdt)
      Value.hiddenAdt vs ∅ (fun w hw => Value.hiddenAdt_substLifetimes σ w)
    rw [Finset.image_empty] at h
    rw [h, Finset.image_union]
    congr 1
    ext x
    simp
  | .bot none _ => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .bot (some v) _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .fnPtr .. => by simp [Value.substLifetimes, Value.hiddenAdt]
  | .ifThenElse _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
  | .ghost v _ => by
    simp only [Value.substLifetimes, Value.hiddenAdt]
    exact Value.hiddenAdt_substLifetimes σ v
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hw; omega)

/-- Renaming the lifetimes of a value renames its retained lists. -/
theorem Value.retained_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).retained = v.retained.map σ
  | .lit _ _ => by simp [Value.substLifetimes, Value.retained]
  | .var _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .tuple vs => by
    simp only [Value.substLifetimes, Value.retained, List.foldl_map]
    rw [← Multiset.map_zero σ]
    exact foldl_add_map _ _ vs 0 (fun w hw => Value.retained_substLifetimes σ w)
  | .mutLoan .. => by simp [Value.substLifetimes, Value.retained]
  | .mutBorrow _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .deadMutBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .cyclicMutLoan .. => by simp [Value.substLifetimes, Value.retained]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .virtualMutLoan _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .fakeMutLoan _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .shrLoan _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .shrBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .deadShrBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .resBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .activatedResBorrow _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .cyclicResBorrow .. => by simp [Value.substLifetimes, Value.retained]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .activatedResLoan _ _ _ _ _ v _ => by
    simp only [Value.substLifetimes, Value.retained, Multiset.map_add, Multiset.map_coe]
    rw [Value.retained_substLifetimes σ v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .box v => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .adt _ _ _ _ _ vs _ => by
    simp only [Value.substLifetimes, Value.retained, List.foldl_map]
    rw [← Multiset.map_zero σ]
    exact foldl_add_map _ _ vs 0 (fun w hw => Value.retained_substLifetimes σ w)
  | .bot none _ => by simp [Value.substLifetimes, Value.retained]
  | .bot (some v) _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .fnPtr .. => by simp [Value.substLifetimes, Value.retained]
  | .ifThenElse _ _ v _ _ => by
    simp only [Value.substLifetimes, Value.retained]
    exact Value.retained_substLifetimes σ v
  | .ghost v _ => by
    simp only [Value.substLifetimes, Value.retained, Multiset.map_add, Multiset.map_coe]
    rw [Value.retained_substLifetimes σ v]
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hw; omega)

theorem Value.hiddenOf_substLifetimes_le (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).hiddenOf ≤ v.hiddenOf.map σ := by
  simp only [Value.hiddenOf, Value.hiddenAdt_substLifetimes, Value.retained_substLifetimes,
    Multiset.map_add]
  have h1 : (v.hiddenAdt.image σ).val ≤ v.hiddenAdt.val.map σ := by
    rw [Finset.image_val]
    exact Multiset.dedup_le _
  exact add_le_add h1 le_rfl

end SubstHT

/-! ### Substitutions identifying no lifetime with one of a set -/

/-- `σ` identifies no lifetime with one of `H`. Proof-only. -/
def LftIsoOn (σ : Lifetime → Lifetime) (H : Finset Lifetime) : Prop :=
  ∀ x y, y ∈ H → σ x = σ y → x = y

namespace LftIsoOn

variable {σ : Lifetime → Lifetime} {H : Finset Lifetime}

theorem mono (h : LftIsoOn σ H) {H' : Finset Lifetime} (hs : H' ⊆ H) : LftIsoOn σ H' :=
  fun x y hy => h x y (hs hy)

theorem of_injective (hσ : Function.Injective σ) (H : Finset Lifetime) : LftIsoOn σ H :=
  fun _ _ _ e => hσ e

theorem mem_image_iff (h : LftIsoOn σ H) {S : Finset Lifetime} (hS : S ⊆ H) {x : Lifetime} :
    σ x ∈ S.image σ ↔ x ∈ S := by
  constructor
  · intro hx
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hx
    rw [h x y (hS hy) e.symm]
    exact hy
  · exact fun hx => Finset.mem_image_of_mem σ hx

theorem not_mem_image (h : LftIsoOn σ H) {S : Finset Lifetime} (hS : S ⊆ H) {x : Lifetime}
    (hx : x ∉ S) : σ x ∉ S.image σ :=
  fun hm => hx ((h.mem_image_iff hS).mp hm)

theorem image_inter (h : LftIsoOn σ H) {A B : Finset Lifetime} (hA : A ⊆ H) :
    (A ∩ B).image σ = A.image σ ∩ B.image σ := by
  refine Finset.Subset.antisymm (Finset.image_inter_subset σ A B) fun x hx => ?_
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA
  obtain ⟨b, hb, e⟩ := Finset.mem_image.mp hxB
  rw [h b a (hA ha) e] at hb
  exact Finset.mem_image_of_mem σ (Finset.mem_inter.mpr ⟨ha, hb⟩)

theorem disjoint_image (h : LftIsoOn σ H) {A B : Finset Lifetime} (hA : A ⊆ H)
    (hd : A ∩ B = ∅) : A.image σ ∩ B.image σ = ∅ := by
  rw [← h.image_inter hA, hd, Finset.image_empty]

theorem injOn (h : LftIsoOn σ H) {A : Finset Lifetime} (hA : A ⊆ H) :
    Set.InjOn σ (A : Set Lifetime) :=
  fun x hx y _ e => (h y x (hA hx) e.symm).symm

theorem nodup_map (h : LftIsoOn σ H) {l : List Lifetime} (hl : l.toFinset ⊆ H)
    (hnd : l.Nodup) : (l.map σ).Nodup :=
  hnd.map_on fun x _ y hy e => h x y (hl (List.mem_toFinset.mpr hy)) e

theorem image_val (h : LftIsoOn σ H) {A : Finset Lifetime} (hA : A ⊆ H) :
    (A.image σ).val = A.val.map σ :=
  Finset.image_val_of_injOn (h.injOn hA)

theorem count_map (h : LftIsoOn σ H) {Y : Multiset Lifetime} (hY : Y.toFinset ⊆ H)
    (y : Lifetime) : (Y.map σ).count (σ y) = Y.count y := by
  by_cases hy : y ∈ Y
  case pos =>
    refine Multiset.count_map_eq_count σ Y (fun a ha b hb e => ?_) y hy
    exact (h b a (hY (Multiset.mem_toFinset.mpr ha)) e.symm).symm
  case neg =>
    rw [Multiset.count_eq_zero_of_notMem hy, Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨z, hz, e⟩
    exact hy (h y z (hY (Multiset.mem_toFinset.mpr hz)) e.symm ▸ hz)

/-- The hidden lifetimes of a value along a substitution identifying none of them. -/
theorem hiddenOf (h : LftIsoOn σ H) {v : Value} (hv : v.hiddenOf.toFinset ⊆ H) :
    (v.substLifetimes σ).hiddenOf = v.hiddenOf.map σ := by
  have hA : v.hiddenAdt ⊆ H := fun x hx => hv (Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hx))))
  simp only [Value.hiddenOf, SubstHT.Value.hiddenAdt_substLifetimes,
    SubstHT.Value.retained_substLifetimes, Multiset.map_add, h.image_val hA]

end LftIsoOn

/-! ### Contexts along a substitution -/

namespace SubstHT

variable {σ : Lifetime → Lifetime}

theorem ctx_withExists (Γ : BC.ExtLftCtx) (X : Finset Lifetime) :
    (Γ.withExists X).substLifetimes σ = (Γ.substLifetimes σ).withExists (X.image σ) := rfl

theorem ctx_withConsumed (Γ : BC.ExtLftCtx) (X : Finset Lifetime) :
    (Γ.withConsumed X).substLifetimes σ = (Γ.substLifetimes σ).withConsumed (X.image σ) := rfl

theorem ctx_seal (Γ : BC.ExtLftCtx) : Γ.seal.substLifetimes σ = (Γ.substLifetimes σ).seal := by
  simp only [BC.ExtLftCtx.seal, BC.ExtLftCtx.substLifetimes, BC.ExtLftCtx.forbidden,
    Finset.image_union, Finset.image_empty]

theorem ctx_ext (Γ₀ : BC.LftCtx) :
    (BC.ExtLftCtx.ext Γ₀).substLifetimes σ = .ext (BC.LftCtx.substLifetimes σ Γ₀) := by
  simp only [BC.ExtLftCtx.ext, BC.ExtLftCtx.substLifetimes, Finset.image_empty]

theorem ctx_forbidden (Γ : BC.ExtLftCtx) :
    (Γ.substLifetimes σ).forbidden = Γ.forbidden.image σ := by
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.substLifetimes, Finset.image_union]

theorem ctx_kill {Γ : BC.ExtLftCtx} (hc : LftSubstCompat σ Γ.ctx) (hX : Γ.exists = ∅)
    (α : Option Lifetime) :
    (Γ.kill α).substLifetimes σ = (Γ.substLifetimes σ).kill (α.map σ) := by
  have hk : BC.LftCtx.substLifetimes σ (Γ.ctx.kill α) =
      (BC.LftCtx.substLifetimes σ Γ.ctx).kill (α.map σ) := by
    have := BC.LftCtx.substLifetimesTight_kill σ Γ.ctx α
    rwa [(LftSubstCompat.kill (Γ := Γ.ctx) α).tight_eq, hc.tight_eq] at this
  simp only [BC.ExtLftCtx.kill, BC.ExtLftCtx.substLifetimes, hX, Finset.empty_inter,
    Finset.image_empty, hk]

theorem ctx_extendC {Γ : BC.ExtLftCtx} (hc : LftSubstCompat σ Γ.ctx) (hX : Γ.exists = ∅)
    (C : List BC.LftOptConstraint) :
    (Γ.extendC C).substLifetimes σ =
      (Γ.substLifetimes σ).extendC (BC.LftOptConstraint.substLifetimes σ C) := by
  have he : BC.LftCtx.substLifetimes σ (Γ.ctx.extend [] C) =
      (BC.LftCtx.substLifetimes σ Γ.ctx).extend [] (BC.LftOptConstraint.substLifetimes σ C) :=
    (hc.extendPre_nil C).extend_subst
  simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.substLifetimes, hX,
    Finset.empty_inter, Finset.image_empty, he]

theorem notForbidden {H : Finset Lifetime} (hiso : LftIsoOn σ H) {Γ : BC.ExtLftCtx}
    (hF : Γ.forbidden ⊆ H) {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    (Γ.substLifetimes σ).NotForbidden (α.map σ) := by
  intro a ha hm
  rcases α with _ | x
  · cases ha
  · simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    rw [ctx_forbidden] at hm
    exact hα x rfl ((hiso.mem_image_iff hF).mp hm)

theorem noForbidden {H : Finset Lifetime} (hiso : LftIsoOn σ H) {Γ : BC.ExtLftCtx}
    (hF : Γ.forbidden ⊆ H) {τ : BC.Value} (hτ : Γ.NoForbidden τ) :
    (Γ.substLifetimes σ).NoForbidden (τ.substLifetimes σ) := by
  unfold BC.ExtLftCtx.NoForbidden at hτ ⊢
  rw [BC.Value.lifetimes_substLifetimes, ctx_forbidden, Finset.inter_comm,
    hiso.disjoint_image hF (by rw [Finset.inter_comm]; exact hτ)]

theorem lftLe {Γ₀ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀) {a b : Option Lifetime}
    (h : BC.LftLe Γ₀ a b) : BC.LftLe (BC.LftCtx.substLifetimes σ Γ₀) (a.map σ) (b.map σ) := by
  have := BC.LftLe.substLifetimesTight σ (Γ := Γ₀) (hc := hc) h
  rwa [hc.tight_eq] at this

theorem lftDead {Γ₀ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀) {a : Option Lifetime}
    (h : BC.LftDead Γ₀ a) : BC.LftDead (BC.LftCtx.substLifetimes σ Γ₀) (a.map σ) :=
  hc.dead_iff.mpr h

theorem filterLe_retarget {Γ₀ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀) {μ : Option Lifetime}
    {Α : BC.LftSet} {S : Finset Lifetime} :
    AlphaRetargetHidden (BC.LftCtx.substLifetimes σ Γ₀) S
      ((BC.LftSet.filterLe Γ₀ μ Α).image (Option.map σ))
      (BC.LftSet.filterLe (BC.LftCtx.substLifetimes σ Γ₀) (μ.map σ) (Α.image (Option.map σ))) := by
  rw [← hc.tight_eq]
  exact .of_kept fun β hβ => (BC.LftSet.filterLe_image_substCompat (hc := hc) β hβ).symm

end SubstHT

/-! ### The transport of the extended premises -/

/-- The transport of extended subtyping and forgettability along `σ`, in contexts compatible
    with `σ` whose forbidden lifetimes are among `H`. Proof-only. -/
structure ExtTransport (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (σ : Lifetime → Lifetime)
    (H : Finset Lifetime) : Prop where
  sub : ∀ {Γ : BC.ExtLftCtx}, LftSubstCompat σ Γ.ctx → Γ.forbidden ⊆ H →
    ∀ {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value},
      BC.ExtSubtype D Δ Γ Α m τ τ' →
      BC.ExtSubtype D Δ (Γ.substLifetimes σ) (Α.image (Option.map σ)) (m.substLifetimes σ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ)
  forget : ∀ {Γ : BC.ExtLftCtx}, LftSubstCompat σ Γ.ctx → Γ.forbidden ⊆ H →
    ∀ {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      BC.ExtForgettable D Δ Γ μ Α inside τ →
      BC.ExtForgettable D Δ (Γ.substLifetimes σ) (μ.map σ) (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ)

namespace SubstHT

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {σ : Lifetime → Lifetime} {H : Finset Lifetime}

theorem chain (hT : ExtTransport D Δ.toBC σ H) (hiso : LftIsoOn σ H) {Γ : BC.ExtLftCtx}
    (hc : LftSubstCompat σ Γ.ctx) (hF : Γ.forbidden ⊆ H) {Y : Multiset Lifetime}
    (hY : Y.toFinset ⊆ H) {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : Chain D Δ Γ Y Α m τ τ') :
    Chain D Δ (Γ.substLifetimes σ) (Y.map σ) (Α.image (Option.map σ)) (m.substLifetimes σ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  obtain ⟨n, τs, Xs, h0, hl, hcount, hsteps⟩ := h
  have hXY : ∀ i, Xs i ⊆ Y.toFinset := fun i x hx => by
    have hpos : 0 < (Finset.univ.filter (fun j => x ∈ Xs j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hc' := hcount x
    change _ ≤ Y.count x at hc'
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
  refine ⟨n, fun i => (τs i).substLifetimes σ, fun i => (Xs i).image σ, congrArg _ h0,
    congrArg _ hl,
    fun γ => ?_, fun i => ?_⟩
  · change _ ≤ (Y.map σ).count γ
    by_cases hγ : ∃ y ∈ Y, σ y = γ
    case pos =>
      obtain ⟨y, hy, rfl⟩ := hγ
      have hyH : y ∈ H := hY (Multiset.mem_toFinset.mpr hy)
      rw [hiso.count_map hY y]
      have hset : Finset.univ.filter (fun i => σ y ∈ (Xs i).image σ) =
          Finset.univ.filter (fun i => y ∈ Xs i) := by
        refine Finset.filter_congr fun i _ => ?_
        exact hiso.mem_image_iff ((hXY i).trans hY)
      rw [hset]
      exact hcount y
    case neg =>
      have hempty : Finset.univ.filter (fun i => γ ∈ (Xs i).image σ) = ∅ := by
        refine Finset.filter_false_of_mem fun i _ hm => hγ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨x, Multiset.mem_toFinset.mp (hXY i hx), rfl⟩
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · have hFi : (Γ.withExists (Γ.exists ∪ Xs i)).forbidden ⊆ H := by
      intro x hx
      simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact hF (Finset.mem_union_left _ hx)
      · exact hY (hXY i hx)
      · exact hF (Finset.mem_union_right _ hx)
    have hs := hT.sub (Γ := Γ.withExists (Γ.exists ∪ Xs i)) hc hFi (hsteps i)
    rw [ctx_withExists, Finset.image_union] at hs
    exact hs

theorem chainForget (hT : ExtTransport D Δ.toBC σ H) (hiso : LftIsoOn σ H)
    {Γ : BC.ExtLftCtx} (hc : LftSubstCompat σ Γ.ctx) (hF : Γ.forbidden ⊆ H)
    {U : Multiset Lifetime} (hU : U.toFinset ⊆ H) {μ : Option Lifetime} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : LLBCA.chainForget D Δ Γ μ Α U inside τ) :
    LLBCA.chainForget D Δ (Γ.substLifetimes σ) (μ.map σ) (Α.image (Option.map σ)) (U.map σ)
      inside (τ.substLifetimes σ) := by
  obtain ⟨Y₁, X, τ', hle, hdisj, hch, hfg⟩ := h
  have hsub : ∀ x ∈ Y₁ + X.val, x ∈ H := fun x hx =>
    hU (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle hx))
  have hY₁ : Y₁.toFinset ⊆ H := fun x hx =>
    hsub x (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hx)))
  have hX : X ⊆ H := fun x hx => hsub x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))
  have hval : (X.image σ).val = X.val.map σ := hiso.image_val hX
  refine ⟨Y₁.map σ, X.image σ, τ'.substLifetimes σ, ?_, ?_, ?_, ?_⟩
  · rw [hval, ← Multiset.map_add]
    exact Multiset.map_le_map hle
  · rw [hval, ← Multiset.map_add, Multiset.toFinset_map]
    exact hiso.disjoint_image (fun x hx => hsub x (Multiset.mem_toFinset.mp hx)) hdisj
  · exact chain hT hiso hc hF hY₁ hch
  · have hFX : (Γ.withExists (Γ.exists ∪ X)).forbidden ⊆ H := by
      intro x hx
      simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact hF (Finset.mem_union_left _ hx)
      · exact hX hx
      · exact hF (Finset.mem_union_right _ hx)
    have hs := hT.forget (Γ := Γ.withExists (Γ.exists ∪ X)) hc hFX hfg
    rw [ctx_withExists, Finset.image_union] at hs
    exact hs

/-! ### Budgets -/

theorem budgetSum_map (Ys : List (Multiset Lifetime)) :
    lftBudgetSum (Ys.map (Multiset.map σ)) = (lftBudgetSum Ys).map σ := by
  unfold lftBudgetSum
  induction Ys with
  | nil => simp
  | cons a l ih => simp [ih]

theorem budgetSumExcept_map (Ys : List (Multiset Lifetime)) (i : Nat) :
    lftBudgetSumExcept (Ys.map (Multiset.map σ)) i = (lftBudgetSumExcept Ys i).map σ := by
  unfold lftBudgetSumExcept
  rw [List.eraseIdx_map]
  exact budgetSum_map _

theorem budgetUnion_map (Us : List (Multiset Lifetime)) :
    lftBudgetUnion (Us.map (Multiset.map σ)) = (lftBudgetUnion Us).image σ := by
  unfold lftBudgetUnion
  induction Us with
  | nil => simp
  | cons a l ih => simp [ih, Finset.image_union, Multiset.toFinset_map]

theorem le_budgetSum : ∀ (Ys : List (Multiset Lifetime)) (i : Nat) (hi : i < Ys.length),
    Ys[i] ≤ lftBudgetSum Ys
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _ => by
    simp only [lftBudgetSum, List.sum_cons, List.getElem_cons_zero]
    exact Multiset.le_add_right a _
  | a :: l, i + 1, hi => by
    simp only [lftBudgetSum, List.sum_cons, List.getElem_cons_succ]
    exact (le_budgetSum l i (by simpa using hi)).trans (Multiset.le_add_left _ a)

theorem fin_sub {A B : Multiset Lifetime} (hle : A ≤ B) (hB : B.toFinset ⊆ H) :
    A.toFinset ⊆ H :=
  fun _ hx => hB (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx)))

theorem hid_sub {v w : Value} (hA : v.hiddenAdt ⊆ w.hiddenAdt) (hR : v.retained ≤ w.retained)
    (hw : w.hiddenOf.toFinset ⊆ H) : v.hiddenOf.toFinset ⊆ H := by
  refine fin_sub ?_ hw
  exact add_le_add (Finset.val_le_iff.mpr hA) hR

theorem subset_foldl_union_acc {β : Type} (f : β → Finset Lifetime) :
    ∀ (l : List β) (acc : Finset Lifetime), acc ⊆ l.foldl (fun a b => a ∪ f b) acc
  | [], _ => subset_rfl
  | b :: l, _ => (Finset.subset_union_left (s₂ := f b)).trans (subset_foldl_union_acc f l _)

theorem subset_foldl_union {β : Type} (f : β → Finset Lifetime) :
    ∀ (l : List β) (acc : Finset Lifetime) (b : β), b ∈ l →
      f b ⊆ l.foldl (fun a b => a ∪ f b) acc
  | [], _, _, hb => absurd hb List.not_mem_nil
  | c :: l, acc, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (Finset.subset_union_right (s₁ := acc)).trans (subset_foldl_union_acc f l _)
    · exact subset_foldl_union f l _ b hb

theorem le_foldl_add_acc {β : Type} (f : β → Multiset Lifetime) :
    ∀ (l : List β) (acc : Multiset Lifetime), acc ≤ l.foldl (fun a b => a + f b) acc
  | [], _ => le_rfl
  | b :: l, acc => (Multiset.le_add_right acc (f b)).trans (le_foldl_add_acc f l _)

theorem le_foldl_add {β : Type} (f : β → Multiset Lifetime) :
    ∀ (l : List β) (acc : Multiset Lifetime) (b : β), b ∈ l →
      f b ≤ l.foldl (fun a b => a + f b) acc
  | [], _, _, hb => absurd hb List.not_mem_nil
  | c :: l, acc, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (Multiset.le_add_left (f b) acc).trans (le_foldl_add_acc f l _)
    · exact le_foldl_add f l _ b hb

/-- The hidden lifetimes of a field are among those of the constructor application. -/
theorem hid_sub_adt {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (hw : (Value.adt T n cons αs? τs vs ηs).hiddenOf.toFinset ⊆ H) {k : Nat}
    (hk : k < vs.length) : vs[k].hiddenOf.toFinset ⊆ H := by
  refine hid_sub (w := .adt T n cons αs? τs vs ηs) ?_ ?_ hw
  · simp only [Value.hiddenAdt]
    exact (subset_foldl_union (fun v => v.hiddenAdt) vs ∅ _ (List.getElem_mem hk)).trans
      Finset.subset_union_left
  · simp only [Value.retained]
    exact le_foldl_add (fun v => v.retained) vs 0 _ (List.getElem_mem hk)

/-! ### Constraint lists, up to membership -/

theorem extend_congr_mem {Γ₀ : BC.LftCtx} {βs : List Lifetime} {C₁ C₂ : List BC.LftOptConstraint}
    (h : ∀ c, c ∈ C₁ ↔ c ∈ C₂) : Γ₀.extend βs C₁ = Γ₀.extend βs C₂ := by
  have hpre : Γ₀.extendPre βs C₁ = Γ₀.extendPre βs C₂ := by
    simp only [BC.LftCtx.extendPre]
    congr 2
    ext c
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filterMap, h]
  rw [BC.LftCtx.extend_eq_killSet, BC.LftCtx.extend_eq_killSet, hpre]
  congr 1
  ext x
  simp only [BC.LftCtx.mem_extendKilled, hpre, h]

theorem extendC_congr_mem {Γ : BC.ExtLftCtx} {C₁ C₂ : List BC.LftOptConstraint}
    (h : ∀ c, c ∈ C₁ ↔ c ∈ C₂) : Γ.extendC C₁ = Γ.extendC C₂ := by
  simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, extend_congr_mem h]

theorem subst_union_mem (A B : List BC.LftOptConstraint) (c : BC.LftOptConstraint) :
    c ∈ BC.LftOptConstraint.substLifetimes σ (A ∪ B) ↔
      c ∈ BC.LftOptConstraint.substLifetimes σ A ∪ BC.LftOptConstraint.substLifetimes σ B := by
  simp only [BC.LftOptConstraint.substLifetimes, List.mem_map, List.mem_union_iff]
  constructor
  · rintro ⟨d, hd | hd, rfl⟩
    · exact Or.inl ⟨d, hd, rfl⟩
    · exact Or.inr ⟨d, hd, rfl⟩
  · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact ⟨d, Or.inl hd, rfl⟩
    · exact ⟨d, Or.inr hd, rfl⟩

end SubstHT

namespace SubstHT

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {σ : Lifetime → Lifetime} {H : Finset Lifetime}

theorem forb_sub {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅) (hC : Γ.consumed ⊆ H) :
    Γ.forbidden ⊆ H := by
  simp only [BC.ExtLftCtx.forbidden, hX, Finset.empty_union]
  exact hC

theorem kill_forb {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅) (hC : Γ.consumed ⊆ H)
    (α : Option Lifetime) : (Γ.kill α).forbidden ⊆ H := by
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, hX, Finset.empty_inter,
    Finset.empty_union]
  exact hC

theorem map_cover {Y : Multiset Lifetime} (hY : Y.toFinset ⊆ H) :
    ∀ a ∈ Y.map σ, a ∈ H.image σ := by
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
  exact Finset.mem_image_of_mem σ (hY (Multiset.mem_toFinset.mpr hy))

theorem hid_cover {v : Value} (hv : v.hiddenOf.toFinset ⊆ H) :
    ∀ a ∈ (v.substLifetimes σ).hiddenOf, a ∈ H.image σ :=
  fun a ha => map_cover hv a (Multiset.mem_of_le (Value.hiddenOf_substLifetimes_le σ v) ha)

theorem forb_cover {Γ : BC.ExtLftCtx} (hF : Γ.forbidden ⊆ H) :
    (Γ.substLifetimes σ).forbidden ⊆ H.image σ := by
  rw [ctx_forbidden]
  exact Finset.image_subset_image hF

theorem toFinset_add_sub {A B : Multiset Lifetime} (hA : A.toFinset ⊆ H) (hB : B.toFinset ⊆ H) :
    (A + B).toFinset ⊆ H := by
  rw [Multiset.toFinset_add]
  exact Finset.union_subset hA hB

theorem disj {A : Multiset Lifetime} {S : Finset Lifetime} (hiso : LftIsoOn σ H)
    (hA : A.toFinset ⊆ H) (hd : A.toFinset ∩ S = ∅) : (A.map σ).toFinset ∩ S.image σ = ∅ := by
  rw [Multiset.toFinset_map]
  exact hiso.disjoint_image hA hd

/-- **LLBC^α forgettability along a substitution**, given the transport of its extended
    premises: the budgets and the hidden lifetimes of the value are among `H`, which `σ`
    identifies with no other lifetime. -/
theorem forgettableU (hT : ExtTransport D Δ.toBC σ H) (hiso : LftIsoOn σ H)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} {v : Value} (h : ForgettableU D Δ Γ μ Α Y U inside v) :
    LftSubstCompat σ Γ.ctx → Γ.exists = ∅ → Γ.consumed ⊆ H → Y.toFinset ⊆ H →
    U.toFinset ⊆ H → v.hiddenOf.toFinset ⊆ H →
    ForgettableU D Δ (Γ.substLifetimes σ) (μ.map σ) (Α.image (Option.map σ)) (Y.map σ)
      (U.map σ) inside (v.substLifetimes σ) := by
  induction h with
  | var hv htv =>
    intro _ _ _ _ _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl htv
  | lit hv =>
    intro _ _ _ _ _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  | deadMutBorrow hv hnf =>
    intro _ hX hC _ _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .deadMutBorrow rfl (notForbidden hiso (forb_sub hX hC) hnf)
  | mutLoan hv hcf =>
    intro hc hX hC _ hU _
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .mutLoan rfl ?_
    simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
      BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt, Option.map_some,
      BC.LftVar.rename] using h'
  | cyclicMutLoan hv hcf =>
    intro hc hX hC _ hU _
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .cyclicMutLoan rfl ?_
    simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
      BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using h'
  | @cyclicMutBorrow Γ μ Α Y U inside v v_c ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c Y₁ hv hY₁ hdisj hch
      _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have hvc : v_c.hiddenOf.toFinset ⊆ H :=
      hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv'
    have hch' := chain hT hiso hc (forb_sub hX hC) (fin_sub hY₁ hU) hch
    rw [Finset.image_empty] at hch'
    have ih' := ih hc hX hC (toFinset_add_sub hvc hY) (toFinset_add_sub hvc hU) hvc
    rw [Multiset.map_add, Multiset.map_add, ← hiso.hiddenOf hvc] at ih'
    simp only [Value.substLifetimes]
    exact .cyclicMutBorrow rfl (Multiset.map_le_map hY₁)
      (disj hiso (fin_sub hY₁ hU) hdisj) hch' ih'
  | virtualMutLoan hv hcf _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .virtualMutLoan rfl ?_ (ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv'))
    simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
      BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt, Option.map_some,
      BC.LftVar.rename] using h'
  | fakeMutLoan hv hall _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    simp only [Value.substLifetimes]
    exact .fakeMutLoan rfl (hall.imp_right (lftDead hc)) (ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv'))
  | shrLoan hv hall _ ih =>
    rename_i vis _ β _
    intro hc hX hC hY hU hv'
    subst hv
    have ih' := ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv')
    simp only [Value.substLifetimes]
    refine .shrLoan rfl (fun hvis => ?_) ?_
    · rcases hall hvis with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (lftDead hc hdead))
      · exact Or.inr (Or.inr ⟨γ.map σ, Finset.mem_image_of_mem _ hγ, lftLe hc hle⟩)
    · cases vis
      case false => exact ih'
      case true =>
        rw [if_pos rfl, Finset.image_insert] at ih'
        exact ih'
  | shrBorrow hv =>
    intro _ _ _ _ _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .shrBorrow rfl
  | deadShrBorrow hv =>
    intro _ _ _ _ _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .deadShrBorrow rfl
  | resBorrow hv h₁ h₂ =>
    intro hc hX hC _ hU _
    subst hv
    simp only [Value.substLifetimes]
    refine .resBorrow rfl (fun hres => ?_) (fun hres => ?_)
    · have h' := chainForget hT hiso hc (forb_sub hX hC) hU (h₁ hres)
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
        BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt, Option.map_some,
        BC.LftVar.rename] using h'
    · have h' := chainForget hT hiso hc (forb_sub hX hC) hU (h₂ hres)
      simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
        BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using h'
  | activatedResBorrow hv hcf _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .activatedResBorrow rfl ?_ (ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv'))
    simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
      BC.LftVar.map_rename_ofOpt] using h'
  | cyclicResBorrow hv hcf =>
    intro hc hX hC _ hU _
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .cyclicResBorrow rfl ?_
    simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
      BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using h'
  | @resLoan Γ μ Α Y U inside v v_c res vis ℓ α₀ β₀ α β τ_p τ_f τs Y₁ hv hY₁ hdisj hch hnf _
      hcf ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have hvc : v_c.hiddenOf.toFinset ⊆ H :=
      hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv'
    have hFk := kill_forb hX hC α
    have hch' := chain hT hiso (LftSubstCompat.kill (Γ := Γ.ctx) α) hFk (fin_sub hY₁ hU) hch
    rw [ctx_kill hc hX α, Finset.image_empty, ← ToBC.substLifetimes σ rfl] at hch'
    have hnf' := noForbidden hiso hFk hnf
    rw [ctx_kill hc hX α, ← ToBC.substLifetimes σ rfl] at hnf'
    have ih' := (ih hc hX hC hY hU hvc).change_alpha_core (filterLe_retarget hc)
      (forb_cover (forb_sub hX hC)) (map_cover hY) (map_cover hU) (hid_cover hvc)
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .resLoan rfl (Multiset.map_le_map hY₁) (disj hiso (fin_sub hY₁ hU) hdisj) hch' hnf'
      ih' ?_
    simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
      BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt] using h'
  | activatedResLoan hv hnf hcf _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .activatedResLoan rfl (notForbidden hiso (forb_sub hX hC) hnf) ?_
      (ih hc hX hC hY hU (hid_sub (by simp [Value.hiddenAdt]) (by
        simp only [Value.retained]; exact Multiset.le_add_right _ _) hv'))
    simpa only [BC.Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
      BC.LftVar.map_rename_ofOpt] using h'
  | ghost hv _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    simp only [Value.substLifetimes]
    exact .ghost rfl (ih hc hX hC hY hU (hid_sub (by simp [Value.hiddenAdt]) (by
      simp only [Value.retained]; exact Multiset.le_add_right _ _) hv'))
  | cyclicResLoan hv hcf =>
    intro hc hX hC _ hU _
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    refine .cyclicResLoan rfl ?_
    simpa only [BC.Value.substLifetimes, latestFuture_substLifetimes,
      BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.map_rename_ofOpt, Option.map_some,
      BC.LftVar.rename] using h'
  | box hv _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    simp only [Value.substLifetimes]
    exact .box rfl (ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv'))
  | @bot Γ μ Α Y U inside v v_inner τ hv =>
    intro _ _ _ _ _ _
    subst hv
    cases v_inner with
    | none =>
      simp only [Value.substLifetimes]
      exact .bot rfl
    | some w =>
      simp only [Value.substLifetimes]
      exact .bot rfl
  | fnPtr hv =>
    intro _ _ _ _ _ _
    subst hv
    simp only [Value.substLifetimes]
    exact .fnPtr rfl
  | @tuple Γ μ Α Y U inside v vs Ys Us hv hlenY hsum hhid hlenU hsumU hUY _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have hYs : ∀ i (hi : i < Ys.length), Ys[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Ys i hi).trans hsum) hY
    have hUs : ∀ i (hi : i < Us.length), Us[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Us i hi).trans hsumU) hU
    simp only [Value.substLifetimes]
    refine .tuple (Ys := Ys.map (Multiset.map σ)) (Us := Us.map (Multiset.map σ)) rfl
      (by simpa using hlenY) (by rw [budgetSum_map]; exact Multiset.map_le_map hsum)
      (fun i hi hi' => ?_) (by simpa using hlenU)
      (by rw [budgetSum_map]; exact Multiset.map_le_map hsumU) (fun i hi hi' => ?_)
      (fun i hi hi' hi'' => ?_)
    · simp only [List.getElem_map]
      exact (Value.hiddenOf_substLifetimes_le σ _).trans
        (Multiset.map_le_map (hhid i (by simpa using hi) (by simpa using hi')))
    · simp only [List.getElem_map]
      exact Multiset.map_le_map (hUY i (by simpa using hi) (by simpa using hi'))
    · have hi₀ : i < vs.length := by simpa using hi
      have hiY : i < Ys.length := by simpa using hi'
      have hiU : i < Us.length := by simpa using hi''
      have h' := ih i hi₀ hiY hiU hc hX hC (hYs i hiY) (hUs i hiU)
        (fin_sub (hhid i hi₀ hiY) (hYs i hiY))
      simpa only [List.getElem_map] using h'
  | @mutBorrow Γ μ Α Y U inside v v_c ℓ β₀ β τ_p_0 τ_p Y₁ hv hY₁ hdisj hch hnf _ ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have hvc : v_c.hiddenOf.toFinset ⊆ H :=
      hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv'
    have hFk := kill_forb hX hC β
    have hch' := chain hT hiso (LftSubstCompat.kill (Γ := Γ.ctx) β) hFk (fin_sub hY₁ hU) hch
    rw [ctx_kill hc hX β, Finset.image_empty, ← ToBC.substLifetimes σ rfl] at hch'
    have hnf' := noForbidden hiso hFk hnf
    rw [ctx_kill hc hX β, ← ToBC.substLifetimes σ rfl] at hnf'
    have ih' := (ih hc hX hC hY hU hvc).change_alpha_core (filterLe_retarget hc)
      (forb_cover (forb_sub hX hC)) (map_cover hY) (map_cover hU) (hid_cover hvc)
    simp only [Value.substLifetimes]
    exact .mutBorrow rfl (Multiset.map_le_map hY₁) (disj hiso (fin_sub hY₁ hU) hdisj) hch'
      hnf' ih'
  | @adt Γ μ Α Y U inside v T T_d n cons αs? τs vs ηs γs Γ' Ys Us hv hd hcons hlenτ hn hlenvs
      hcf hγnil hγ hγc hΓ' hlenY hlenU hbud hbudf hUY _ ih =>
    intro hc hX hC hY hU hv'
    subst hv hΓ'
    have hF := forb_sub hX hC
    have hγH : γs.toFinset ⊆ H := by
      cases cons
      case false =>
        rw [hγnil rfl]
        exact Finset.empty_subset _
      case true =>
        obtain ⟨-, hγU, -⟩ := hbud rfl
        have h₁ := fin_sub ((Multiset.le_add_right _ _).trans hγU) hU
        rwa [List.toFinset_coe] at h₁
    have hηH : ηs.toFinset ⊆ H := fun x hx => hv' (Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr (by
        simp only [Value.hiddenAdt]
        exact Finset.mem_union_right _ hx)))))
    have hvs : ∀ k (hk : k < vs.length), vs[k].hiddenOf.toFinset ⊆ H := fun k hk =>
      hid_sub_adt hv' hk
    have hYs : ∀ k (hk : k < Ys.length), Ys[k].toFinset ⊆ H := by
      intro k hk
      cases cons
      case true => exact fin_sub ((le_budgetSum Ys k hk).trans (hbud rfl).1) hY
      case false =>
        rw [hbudf rfl k (by omega) hk]
        exact hvs k (by omega)
    have hUs : ∀ k (hk : k < Us.length), Us[k].toFinset ⊆ H := fun k hk =>
      fin_sub (hUY k hk (by omega)) (hYs k (by omega))
    -- the constraints
    have hCmem : ∀ c, c ∈ BC.LftOptConstraint.substLifetimes σ
        (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs) ↔
        c ∈ BC.LftOptConstraint.leEach (μ.map σ) (ηs.map σ) ∪
          BC.LftOptConstraint.leEach (μ.map σ) (γs.map σ) := fun c => by
      rw [subst_union_mem, BC.LftOptConstraint.substLifetimes_leEach',
        BC.LftOptConstraint.substLifetimes_leEach']
    have hext := ctx_extendC hc hX
      (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)
    rw [extendC_congr_mem hCmem] at hext
    have hctxk : ((Γ.extendC (BC.LftOptConstraint.leEach μ ηs ∪
          BC.LftOptConstraint.leEach μ γs)).withConsumed
          (if cons then (Γ.extendC (BC.LftOptConstraint.leEach μ ηs ∪
            BC.LftOptConstraint.leEach μ γs)).consumed else ∅)).substLifetimes σ =
        ((Γ.substLifetimes σ).extendC (BC.LftOptConstraint.leEach (μ.map σ) (ηs.map σ) ∪
          BC.LftOptConstraint.leEach (μ.map σ) (γs.map σ))).withConsumed
          (if cons then ((Γ.substLifetimes σ).extendC
            (BC.LftOptConstraint.leEach (μ.map σ) (ηs.map σ) ∪
              BC.LftOptConstraint.leEach (μ.map σ) (γs.map σ))).consumed else ∅) := by
      rw [ctx_withConsumed, hext]
      cases cons
      case false => simp only [Bool.false_eq_true, if_false, Finset.image_empty]
      case true =>
        simp only [if_true]
        rfl
    simp only [Value.substLifetimes]
    refine .adt (γs := γs.map σ) (Ys := Ys.map (Multiset.map σ))
      (Us := Us.map (Multiset.map σ)) rfl hd (hcons.trans Option.map_eq_none_iff.symm)
      (by simpa using hlenτ) hn (by simpa using hlenvs) (fun hcf' => ?_)
      (fun hc' => by rw [hγnil hc', List.map_nil]) (fun hne => ?_) ?_ rfl
      (by simpa using hlenY) (by simpa using hlenU) (fun hc' => ?_) (fun hc' k hk hk' => ?_)
      (fun k hk hk' => ?_) (fun k hk hk' hk'' => ?_)
    · obtain ⟨αs, hαs, hlen, hcf₀⟩ := hcf hcf'
      subst hαs
      refine ⟨αs.map (Option.map σ), rfl, by simpa using hlen, ?_⟩
      have h' := chainForget hT hiso hc hF hU hcf₀
      simpa only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename] using h'
    · have hne' : γs ≠ [] := fun he => hne (by rw [he, List.map_nil])
      obtain ⟨hl, hnd⟩ := hγ hne'
      exact ⟨by simpa using hl, hiso.nodup_map hγH hnd⟩
    · rw [show (γs.map σ).toFinset = γs.toFinset.image σ by ext; simp]
      exact hiso.disjoint_image hγH hγc
    · obtain ⟨h₁, h₂, h₃⟩ := hbud hc'
      refine ⟨by rw [budgetSum_map]; exact Multiset.map_le_map h₁, ?_, fun k hk hk' => ?_⟩
      · rw [budgetSum_map, ← Multiset.map_coe, ← Multiset.map_add]
        exact Multiset.map_le_map h₂
      · simp only [List.getElem_map]
        exact (Value.hiddenOf_substLifetimes_le σ _).trans
          (Multiset.map_le_map (h₃ k (by simpa using hk) (by simpa using hk')))
    · have hk₀ : k < vs.length := by simpa using hk
      simp only [List.getElem_map]
      rw [hbudf hc' k hk₀ (by simpa using hk'), hiso.hiddenOf (hvs k hk₀)]
    · simp only [List.getElem_map]
      exact Multiset.map_le_map (hUY k (by simpa using hk) (by simpa using hk'))
    · have hk₀ : k < vs.length := by simpa using hk
      have hkY : k < Ys.length := by simpa using hk'
      have hkU : k < Us.length := by simpa using hk''
      have hX' : ((Γ.extendC (BC.LftOptConstraint.leEach μ ηs ∪
          BC.LftOptConstraint.leEach μ γs)).withConsumed
          (if cons then (Γ.extendC (BC.LftOptConstraint.leEach μ ηs ∪
            BC.LftOptConstraint.leEach μ γs)).consumed else ∅)).exists = ∅ := by
        simp [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hX]
      have hC' : ((Γ.extendC (BC.LftOptConstraint.leEach μ ηs ∪
          BC.LftOptConstraint.leEach μ γs)).withConsumed
          (if cons then (Γ.extendC (BC.LftOptConstraint.leEach μ ηs ∪
            BC.LftOptConstraint.leEach μ γs)).consumed else ∅)).consumed ⊆ H := by
        cases cons
        case false => exact Finset.empty_subset _
        case true => exact hC
      have h' := ih k hk₀ hkY hkU (hc.extend_nil _) hX' hC' (hYs k hkY) (hUs k hkU) (hvs k hk₀)
      rw [hctxk] at h'
      simpa only [List.getElem_map] using h'
  | ifThenElse hv _ hcf ih =>
    intro hc hX hC hY hU hv'
    subst hv
    have h' := chainForget hT hiso hc (forb_sub hX hC) hU hcf
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl (ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv')) h'

theorem budgetSumExcept_le : ∀ (Us : List (Multiset Lifetime)) (i : Nat),
    lftBudgetSumExcept Us i ≤ lftBudgetSum Us
  | [], _ => le_rfl
  | a :: l, 0 => by
    simp only [lftBudgetSumExcept, lftBudgetSum, List.eraseIdx_cons_zero, List.sum_cons]
    exact Multiset.le_add_left _ a
  | a :: l, i + 1 => by
    simp only [lftBudgetSumExcept, lftBudgetSum, List.eraseIdx_cons_succ, List.sum_cons]
    exact add_le_add le_rfl (budgetSumExcept_le l i)

theorem optLftSet_map (l : List (Option Lifetime)) :
    optLftSet (l.map (Option.map σ)) = (optLftSet l).image σ := by
  ext x
  simp only [optLftSet, List.mem_toFinset, List.mem_filterMap, List.mem_map, id,
    Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨b, hb, rfl⟩, ha⟩
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨y, ⟨_, hb, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hb, rfl⟩, rfl⟩

theorem tyLftsUnion_map (τs : List BC.Value) :
    tyLftsUnion (τs.map (BC.Value.substLifetimes σ)) = (tyLftsUnion τs).image σ := by
  unfold tyLftsUnion
  induction τs with
  | nil => simp
  | cons a l ih => simp [ih, Finset.image_union, BC.Value.lifetimes_substLifetimes]

theorem bindable {v : Value} {ηs : List Lifetime} (h : Value.Bindable v ηs) :
    Value.Bindable (v.substLifetimes σ) (ηs.map σ) := by
  cases h with
  | deadMutBorrow hv =>
    subst hv
    simp only [Value.substLifetimes]
    exact .deadMutBorrow rfl
  | activatedResLoan hv =>
    subst hv
    simp only [Value.substLifetimes]
    exact .activatedResLoan rfl

theorem compatType {D : BC.DeclCtx} {v : Value} {τ : BC.Value} (h : CompatType D v τ) :
    CompatType D (v.substLifetimes σ) (τ.substLifetimes σ) := by
  unfold CompatType at h ⊢
  rw [ToBC.substLifetimes σ rfl]
  exact BC.Compat.substLifetimes σ h

/-- The lifetimes held by the root of a value, along a substitution identifying none of its
    hidden lifetimes. -/
theorem own_map_le (hiso : LftIsoOn σ H) {v : Value} (hv : v.hiddenOf.toFinset ⊆ H) :
    ((v.own : Multiset Lifetime)).map σ ≤ ((v.substLifetimes σ).own : Multiset Lifetime) := by
  cases v with
  | adt T n cons αs? τs vs ηs =>
    cases cons
    case true => simp [Value.own, Value.substLifetimes]
    case false => simp [Value.own, Value.substLifetimes]
  | deadMutBorrow => simp [Value.own, Value.substLifetimes]
  | activatedResLoan => simp [Value.own, Value.substLifetimes]
  | ghost => simp [Value.own, Value.substLifetimes]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c =>
    have hvc : v_c.hiddenOf.toFinset ⊆ H :=
      hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv
    simp only [Value.own, Value.substLifetimes, Multiset.coe_toList, hiso.hiddenOf hvc]
    exact le_rfl
  | lit => simp [Value.own, Value.substLifetimes]
  | var => simp [Value.own, Value.substLifetimes]
  | tuple => simp [Value.own, Value.substLifetimes]
  | mutLoan => simp [Value.own, Value.substLifetimes]
  | mutBorrow => simp [Value.own, Value.substLifetimes]
  | cyclicMutLoan => simp [Value.own, Value.substLifetimes]
  | virtualMutLoan => simp [Value.own, Value.substLifetimes]
  | fakeMutLoan => simp [Value.own, Value.substLifetimes]
  | shrLoan => simp [Value.own, Value.substLifetimes]
  | shrBorrow => simp [Value.own, Value.substLifetimes]
  | deadShrBorrow => simp [Value.own, Value.substLifetimes]
  | resBorrow => simp [Value.own, Value.substLifetimes]
  | activatedResBorrow => simp [Value.own, Value.substLifetimes]
  | cyclicResBorrow => simp [Value.own, Value.substLifetimes]
  | resLoan => simp [Value.own, Value.substLifetimes]
  | cyclicResLoan => simp [Value.own, Value.substLifetimes]
  | box => simp [Value.own, Value.substLifetimes]
  | bot w τ =>
    cases w with
    | none => simp [Value.own, Value.substLifetimes]
    | some w => simp [Value.own, Value.substLifetimes]
  | fnPtr => simp [Value.own, Value.substLifetimes]
  | ifThenElse => simp [Value.own, Value.substLifetimes]

theorem seal_forb {Γ : BC.ExtLftCtx} (hF : Γ.forbidden ⊆ H) : Γ.seal.forbidden ⊆ H := by
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.seal, Finset.empty_union]
  exact hF

theorem sub_seal (hT : ExtTransport D Δ.toBC σ H) {Γ : BC.ExtLftCtx}
    (hc : LftSubstCompat σ Γ.ctx) (hF : Γ.forbidden ⊆ H) {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (h : BC.ExtSubtype D Δ.toBC Γ.seal Α m τ τ') :
    BC.ExtSubtype D Δ.toBC (Γ.substLifetimes σ).seal (Α.image (Option.map σ))
      (m.substLifetimes σ) (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  have h' := hT.sub (Γ := Γ.seal) hc (seal_forb hF) h
  rwa [ctx_seal] at h'

theorem withConsumed_budget (Γ : BC.ExtLftCtx) (S : Multiset Lifetime) :
    (Γ.withConsumed (Γ.consumed ∪ S.toFinset)).substLifetimes σ =
      (Γ.substLifetimes σ).withConsumed ((Γ.substLifetimes σ).consumed ∪ (S.map σ).toFinset) := by
  rw [ctx_withConsumed, Finset.image_union, Multiset.toFinset_map]
  rfl

/-- **LLBC^α positional typing along a substitution**, given the transport of its extended
    premises: the budgets and the hidden lifetimes of the value are among `H`, which `σ`
    identifies with no other lifetime. -/
theorem hasTypeY (hT : ExtTransport D Δ.toBC σ H) (hiso : LftIsoOn σ H)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    LftSubstCompat σ Γ.ctx → Γ.exists = ∅ → Γ.consumed ⊆ H → Y.toFinset ⊆ H →
    U.toFinset ⊆ H → v.hiddenOf.toFinset ⊆ H →
    HasTypeY D Δ (Γ.substLifetimes σ) (Α.image (Option.map σ)) (Y.map σ) (U.map σ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h with
  | @exact Γ Α Y U v τ hτ hhid hnf =>
    intro hc hX hC hY hU hv
    subst hτ
    refine .exact (ToBC.substLifetimes σ rfl).symm ?_ ?_
    · rw [hiso.hiddenOf hv]
      have h₁ : v.hiddenOf ≤ Y + (v.own : Multiset Lifetime) := tsub_le_iff_right.mp hhid
      have h₂ := Multiset.map_le_map (f := σ) h₁
      rw [Multiset.map_add] at h₂
      exact tsub_le_iff_right.mpr (h₂.trans (add_le_add le_rfl (own_map_le hiso hv)))
    · rw [ToBC.substLifetimes σ rfl]
      exact noForbidden hiso (forb_sub hX hC) hnf
  | @tail Γ Α Y U Y₁ U₁ Y₂ v τ τ' hty hch hYle hUle hUY hbind hdisj hnf ih =>
    intro hc hX hC hY hU hv
    have hY₁ : Y₁.toFinset ⊆ H := fin_sub ((Multiset.le_add_right _ _).trans hYle) hY
    have hY₂ : Y₂.toFinset ⊆ H := fin_sub ((Multiset.le_add_left _ _).trans hYle) hY
    have hU₁ : U₁.toFinset ⊆ H := fin_sub hUY hY₁
    refine .tail (ih hc hX hC hY₁ hU₁ hv) (chain hT hiso hc (forb_sub hX hC) hY₂ hch)
      (by rw [← Multiset.map_add]; exact Multiset.map_le_map hYle)
      (by rw [← Multiset.map_add]; exact Multiset.map_le_map hUle) (Multiset.map_le_map hUY)
      (fun hne => ?_) (disj hiso hY₂ hdisj) (noForbidden hiso (forb_sub hX hC) hnf)
    have hne' : Y₂ ≠ ∅ := fun he => hne (by rw [he]; rfl)
    obtain ⟨ηs, hb, hle⟩ := hbind hne'
    refine ⟨ηs.map σ, bindable hb, ?_⟩
    rw [← Multiset.map_add, ← Multiset.map_coe]
    exact Multiset.map_le_map hle
  | @tuple Γ Α Y U source target vs τs Ys Us hs ht hlenτ hlenY hsum hhid hlenU hsumU hUY _ ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    have hYs : ∀ i (hi : i < Ys.length), Ys[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Ys i hi).trans hsum) hY
    have hUs : ∀ i (hi : i < Us.length), Us[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Us i hi).trans hsumU) hU
    simp only [Value.substLifetimes, BC.Value.substLifetimes]
    refine .tuple (Ys := Ys.map (Multiset.map σ)) (Us := Us.map (Multiset.map σ)) rfl rfl
      (by simpa using hlenτ) (by simpa using hlenY)
      (by rw [budgetSum_map]; exact Multiset.map_le_map hsum) (fun i hi hi₁ => ?_)
      (by simpa using hlenU) (by rw [budgetSum_map]; exact Multiset.map_le_map hsumU)
      (fun i hi hi₁ => ?_) (fun i hi hi₁ hi₂ hi₃ => ?_)
    · simp only [List.getElem_map]
      exact (Value.hiddenOf_substLifetimes_le σ _).trans
        (Multiset.map_le_map (hhid i (by simpa using hi) (by simpa using hi₁)))
    · simp only [List.getElem_map]
      exact Multiset.map_le_map (hUY i (by simpa using hi) (by simpa using hi₁))
    · have hi₀ : i < vs.length := by simpa using hi
      have hiτ : i < τs.length := by simpa using hi₁
      have hiY : i < Ys.length := by simpa using hi₂
      have hiU : i < Us.length := by simpa using hi₃
      have hC' : (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)).consumed ⊆
          H := Finset.union_subset hC (fin_sub ((budgetSumExcept_le Us i).trans hsumU) hU)
      have h' := ih i hi₀ hiτ hiY hiU hc hX hC' (hYs i hiY) (hUs i hiU)
        (fin_sub (hhid i hi₀ hiY) (hYs i hiY))
      rw [withConsumed_budget, ← budgetSumExcept_map] at h'
      simpa only [List.getElem_map] using h'
  | @cons Γ Α Y U source target T n αs? τs υs ηs τs' Ys Us hs ht hlenτ hlenY hsum hhid hlenU
      hsumU hUY _ ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    have hηH : ηs.toFinset ⊆ H := fun x hx => hv (Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr (by
        simp only [Value.hiddenAdt]
        exact Finset.mem_union_right _ hx)))))
    have hYs : ∀ i (hi : i < Ys.length), Ys[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Ys i hi).trans hsum) hY
    have hUs : ∀ i (hi : i < Us.length), Us[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Us i hi).trans hsumU) hU
    simp only [Value.substLifetimes, BC.Value.substLifetimes]
    refine .cons (Ys := Ys.map (Multiset.map σ)) (Us := Us.map (Multiset.map σ)) rfl rfl
      (by simpa using hlenτ) (by simpa using hlenY)
      (by rw [budgetSum_map]; exact Multiset.map_le_map hsum) (fun i hi hi₁ => ?_)
      (by simpa using hlenU) (by rw [budgetSum_map]; exact Multiset.map_le_map hsumU)
      (fun i hi hi₁ => ?_) (fun i hi hi₁ hi₂ hi₃ => ?_)
    · simp only [List.getElem_map]
      exact (Value.hiddenOf_substLifetimes_le σ _).trans
        (Multiset.map_le_map (hhid i (by simpa using hi) (by simpa using hi₁)))
    · simp only [List.getElem_map]
      exact Multiset.map_le_map (hUY i (by simpa using hi) (by simpa using hi₁))
    · have hi₀ : i < υs.length := by simpa using hi
      have hiτ : i < τs'.length := by simpa using hi₁
      have hiY : i < Ys.length := by simpa using hi₂
      have hiU : i < Us.length := by simpa using hi₃
      have hC' : (Γ.withConsumed (Γ.consumed ∪ ηs.toFinset ∪
          (lftBudgetSumExcept Us i).toFinset)).consumed ⊆ H :=
        Finset.union_subset (Finset.union_subset hC hηH)
          (fin_sub ((budgetSumExcept_le Us i).trans hsumU) hU)
      have h' := ih i hi₀ hiτ hiY hiU hc hX hC' (hYs i hiY) (hUs i hiU)
        (fin_sub (hhid i hi₀ hiY) (hYs i hiY))
      rw [ctx_withConsumed, Finset.image_union, Finset.image_union, ← Multiset.toFinset_map,
        ← budgetSumExcept_map,
        show ηs.toFinset.image σ = (ηs.map σ).toFinset by ext; simp] at h'
      simp only [List.getElem_map] at h' ⊢
      exact h'
  | @fold Γ Α Y U source target T T_d n αs? αs' τs τs' υs ηs τf Ys Us hs ht hd hn hlenα hlenτ
      hcomp hηlen hηnd hηc hnfα hnfτ hηd hτf hlenυ hlenY hsum hhid hlenU hsumU hUY hηU _ ih =>
    intro hc hX hC hY hU hv
    subst hs ht hτf
    have hF := forb_sub hX hC
    have hηH : ηs.toFinset ⊆ H := by
      have h₁ := fin_sub ((Multiset.le_add_right _ _).trans hsum) hY
      rwa [List.toFinset_coe] at h₁
    have hYs : ∀ i (hi : i < Ys.length), Ys[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Ys i hi).trans ((Multiset.le_add_left _ _).trans hsum)) hY
    have hUs : ∀ i (hi : i < Us.length), Us[i].toFinset ⊆ H := fun i hi =>
      fin_sub ((le_budgetSum Us i hi).trans ((Multiset.le_add_left _ _).trans hsumU)) hU
    have hηmap : (ηs.map σ).toFinset = ηs.toFinset.image σ := by
      ext
      simp
    have hτf' : T_d.fieldTypes n (αs'.map (Option.map σ)) (τs'.map (BC.Value.substLifetimes σ))
        ((ηs.map σ).map some) =
        (T_d.fieldTypes n αs' τs' (ηs.map some)).map (BC.Value.substLifetimes σ) := by
      have h := BC.TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (σ := σ) (n := n)
        (αs := αs') (τs := τs') (γs := ηs.map some) rfl
      rwa [List.map_map, show (Option.map σ ∘ some) = (some ∘ σ) from rfl, ← List.map_map]
        at h
    simp only [Value.substLifetimes, BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .fold (Ys := Ys.map (Multiset.map σ)) (Us := Us.map (Multiset.map σ)) rfl rfl hd hn
      (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hηlen)
      (hiso.nodup_map hηH hηnd) (by rw [hηmap]; exact hiso.disjoint_image hηH hηc)
      (fun i hi => ?_) (fun j hj => ?_) ?_ hτf' (by simpa using hlenυ) (by simpa using hlenY)
      ?_ (fun i hi hi₁ => ?_) (by simpa using hlenU) ?_ (fun i hi hi₁ => ?_) ?_
      (fun i hi hi₁ hi₂ hi₃ => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcomp j (by simpa using hj))
    · simpa only [List.getElem_map] using notForbidden hiso hF (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using noForbidden hiso hF (hnfτ j (by simpa using hj))
    · rw [hηmap, optLftSet_map, tyLftsUnion_map, ← Finset.image_union]
      exact hiso.disjoint_image hηH hηd
    · rw [budgetSum_map, ← Multiset.map_coe, ← Multiset.map_add]
      exact Multiset.map_le_map hsum
    · simp only [List.getElem_map]
      exact (Value.hiddenOf_substLifetimes_le σ _).trans
        (Multiset.map_le_map (hhid i (by simpa using hi) (by simpa using hi₁)))
    · rw [budgetSum_map, ← Multiset.map_coe, ← Multiset.map_add]
      exact Multiset.map_le_map hsumU
    · simp only [List.getElem_map]
      exact Multiset.map_le_map (hUY i (by simpa using hi) (by simpa using hi₁))
    · rw [hηmap, budgetUnion_map]
      exact hiso.disjoint_image hηH hηU
    · have hi₀ : i < υs.length := by simpa using hi
      have hiτ : i < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by simpa using hi₁
      have hiY : i < Ys.length := by simpa using hi₂
      have hiU : i < Us.length := by simpa using hi₃
      have hC' : (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)).consumed ⊆
          H := Finset.union_subset hC
            (fin_sub ((budgetSumExcept_le Us i).trans ((Multiset.le_add_left _ _).trans hsumU)) hU)
      have h' := ih i hi₀ hiτ hiY hiU hc hX hC' (hYs i hiY) (hUs i hiU)
        (fin_sub (hhid i hi₀ hiY) (hYs i hiY))
      rw [withConsumed_budget, ← budgetSumExcept_map] at h'
      simpa only [List.getElem_map] using h'
  | @mutBorrow Γ Α Y U Y_c U_c source target ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c hs ht hge hnf hsub
      hnfp hnfp' hYc hUc hUYc hdisj hty ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    have hvc : v_c.hiddenOf.toFinset ⊆ H :=
      hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv
    have hF := forb_sub hX hC
    have hYc' : Y_c.toFinset ⊆ H := fin_sub hYc hY
    have hUc' : U_c.toFinset ⊆ H := fin_sub hUc hU
    have ih' := (ih hc hX hC hYc' hUc' hvc).retarget_alpha (Multiset.map_le_map hUYc)
      (S := H.image σ) (by simp [BC.ExtLftCtx.substLifetimes, hX]) (map_cover hYc')
      (by
        rw [show (Γ.substLifetimes σ).consumed = Γ.consumed.image σ from rfl]
        exact Finset.image_subset_image hC)
      (hid_cover hvc) (filterLe_retarget hc)
    have hs' := sub_seal hT hc hF hsub
    rw [Finset.image_empty] at hs'
    simp only [Value.substLifetimes, BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutBorrow rfl rfl (lftLe hc hge)
      ⟨notForbidden hiso hF hnf.1, notForbidden hiso hF hnf.2⟩ hs'
      (noForbidden hiso hF hnfp) (noForbidden hiso hF hnfp') (Multiset.map_le_map hYc)
      (Multiset.map_le_map hUc) (Multiset.map_le_map hUYc) ?_ ih'
    rw [show [α.map σ, β.map σ] = [α, β].map (Option.map σ) from rfl, optLftSet_map,
      BC.Value.lifetimes_substLifetimes, BC.Value.lifetimes_substLifetimes,
      ← Finset.image_union, ← Finset.image_union]
    exact disj hiso hUc' hdisj
  | @cyclicMutBorrow Γ Α Y U Y₂ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hs ht
      hge hnf hsub hnfp hnfp' hY₂h hY₂U hY₂c hdisj hch hnfc hnfc' hty ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    have hvc : v_c.hiddenOf.toFinset ⊆ H :=
      hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv
    have hF := forb_sub hX hC
    have hY₂ : Y₂.toFinset ⊆ H := fin_sub hY₂h hvc
    have ih' := ih hc rfl (Finset.empty_subset _) hvc hvc hvc
    rw [ctx_ext, Finset.image_empty, ← hiso.hiddenOf hvc] at ih'
    have hs' := sub_seal hT hc hF hsub
    rw [Finset.image_empty] at hs'
    have hch' := chain hT hiso hc hF hY₂ hch
    rw [Finset.image_empty] at hch'
    simp only [Value.substLifetimes, BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .cyclicMutBorrow rfl rfl (lftLe hc hge)
      ⟨notForbidden hiso hF hnf.1, notForbidden hiso hF hnf.2⟩ hs'
      (noForbidden hiso hF hnfp) (noForbidden hiso hF hnfp')
      (by rw [hiso.hiddenOf hvc]; exact Multiset.map_le_map hY₂h) (Multiset.map_le_map hY₂U)
      (disj hiso hY₂ hY₂c) ?_ hch' (noForbidden hiso hF hnfc) (noForbidden hiso hF hnfc') ih'
    rw [show [α.map σ, β.map σ] = [α, β].map (Option.map σ) from rfl, optLftSet_map,
      BC.Value.lifetimes_substLifetimes, BC.Value.lifetimes_substLifetimes,
      ← Finset.image_union, ← Finset.image_union]
    exact disj hiso hY₂ hdisj
  | @resLoan Γ Α Y U Y_c U_c source target ℓ α₀ β₀ α α' β β' vis τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c
      hs ht hα hβ hnf hsubp hsubf hnfp hnfp' hnff hnff' hYc hUc hUYc hdisj hty ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    have hvc : v_c.hiddenOf.toFinset ⊆ H :=
      hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv
    have hF := forb_sub hX hC
    have hYc' : Y_c.toFinset ⊆ H := fin_sub hYc hY
    have hUc' : U_c.toFinset ⊆ H := fin_sub hUc hU
    have ih' := (ih hc hX hC hYc' hUc' hvc).retarget_alpha (Multiset.map_le_map hUYc)
      (S := H.image σ) (by simp [BC.ExtLftCtx.substLifetimes, hX]) (map_cover hYc')
      (by
        rw [show (Γ.substLifetimes σ).consumed = Γ.consumed.image σ from rfl]
        exact Finset.image_subset_image hC)
      (hid_cover hvc) (filterLe_retarget hc)
    have hsp := sub_seal hT hc hF hsubp
    rw [Finset.image_empty] at hsp
    have hsf := sub_seal hT hc hF hsubf
    rw [← latestFuture_substLifetimes] at hsf
    have hnff₁ := noForbidden hiso hF hnff
    rw [← latestFuture_substLifetimes] at hnff₁
    simp only [Value.substLifetimes, BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .resLoan rfl rfl (lftLe hc hα) (lftLe hc hβ)
      ⟨notForbidden hiso hF hnf.1, notForbidden hiso hF hnf.2.1,
        notForbidden hiso hF hnf.2.2.1, notForbidden hiso hF hnf.2.2.2⟩ hsp hsf
      (noForbidden hiso hF hnfp) (noForbidden hiso hF hnfp') hnff₁ (noForbidden hiso hF hnff')
      (Multiset.map_le_map hYc) (Multiset.map_le_map hUc) (Multiset.map_le_map hUYc) ?_ ih'
    rw [show [α.map σ, α'.map σ, β.map σ, β'.map σ] = [α, α', β, β'].map (Option.map σ) from rfl,
      optLftSet_map, latestFuture_substLifetimes, BC.Value.lifetimes_substLifetimes,
      BC.Value.lifetimes_substLifetimes, BC.Value.lifetimes_substLifetimes,
      BC.Value.lifetimes_substLifetimes, ← Finset.image_union, ← Finset.image_union,
      ← Finset.image_union, ← Finset.image_union]
    exact disj hiso hUc' hdisj
  | @shrLoanHidden Γ Α Y U source v τ ℓ α hs hty ih =>
    intro hc hX hC hY hU hv
    subst hs
    simp only [Value.substLifetimes]
    exact .shrLoanHidden rfl (ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv))
  | @ghost Γ Α Y U source v τ ηs hs hty ih =>
    intro hc hX hC hY hU hv
    subst hs
    simp only [Value.substLifetimes]
    exact .ghost rfl (ih hc hX hC hY hU (hid_sub (by simp [Value.hiddenAdt]) (by
      simp only [Value.retained]; exact Multiset.le_add_right _ _) hv))
  | @box Γ Α Y U source target v τ hs ht hty ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    simp only [Value.substLifetimes, BC.Value.substLifetimes]
    exact .box rfl rfl (ih hc hX hC hY hU
      (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv))
  | @bot Γ Α Y U Y₁ v target τ_b τ' X ht hXU hXh hdisj hch hfg hcomp hf₀ hct hnf =>
    intro hc hX hC hY hU hv
    subst ht
    have hF := forb_sub hX hC
    have hsub : ∀ x ∈ Y₁ + X.val, x ∈ H := fun x hx =>
      hv (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hXh hx))
    have hY₁ : Y₁.toFinset ⊆ H := fun x hx =>
      hsub x (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hx)))
    have hXH : X ⊆ H := fun x hx => hsub x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))
    have hval : (X.image σ).val = X.val.map σ := hiso.image_val hXH
    have hFX : (Γ.withExists (Γ.exists ∪ X)).forbidden ⊆ H := by
      intro x hx
      simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact hF (Finset.mem_union_left _ hx)
      · exact hXH hx
      · exact hF (Finset.mem_union_right _ hx)
    have hfg' := hT.forget (Γ := Γ.withExists (Γ.exists ∪ X)) hc hFX hfg
    rw [ctx_withExists, Finset.image_union, Option.map_none] at hfg'
    have hf₀' := forgettableU hT hiso hf₀ hc rfl (Finset.empty_subset _) hv hv hv
    rw [ctx_ext, Option.map_none, ← hiso.hiddenOf hv] at hf₀'
    have hnf' := noForbidden hiso hF hnf
    rw [← ToBC.substLifetimes σ rfl] at hnf'
    have hch' := chain hT hiso hc hF hY₁ hch
    rw [← ToBC.substLifetimes σ rfl] at hch'
    simp only [BC.Value.substLifetimes]
    refine .bot (Y₁ := Y₁.map σ) (X := X.image σ) (τ' := τ'.substLifetimes σ) rfl ?_ ?_ ?_
      hch' hfg' (BC.Compat.substLifetimes σ hcomp) hf₀'
      (compatType hct) hnf'
    · rw [hval, ← Multiset.map_add]
      exact Multiset.map_le_map hXU
    · rw [hval, ← Multiset.map_add, hiso.hiddenOf hv]
      exact Multiset.map_le_map hXh
    · rw [hval, ← Multiset.map_add]
      exact disj hiso (fun x hx => hsub x (Multiset.mem_toFinset.mp hx)) hdisj
  | @ifThenElseTrue Γ Α Y U Y_v U_v source v target τ_i_0 τ τ' s hs ht hYv hUv hUYv hdisj hnf hty
      ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    have hUv' : U_v.toFinset ⊆ H := fin_sub hUv hU
    simp only [Value.substLifetimes, BC.Value.substLifetimes]
    refine .ifThenElseTrue rfl rfl (Multiset.map_le_map hYv) (Multiset.map_le_map hUv)
      (Multiset.map_le_map hUYv) ?_ (noForbidden hiso (forb_sub hX hC) hnf)
      (ih hc hX hC (fin_sub hYv hY) hUv'
        (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv))
    rw [BC.Value.lifetimes_substLifetimes]
    exact disj hiso hUv' hdisj
  | @ifThenElseFalse Γ Α Y U Y_v U_v source v target τ_i_0 τ τ' s hs ht hYv hUv hUYv hdisj hnf
      hty ih =>
    intro hc hX hC hY hU hv
    subst hs ht
    have hUv' : U_v.toFinset ⊆ H := fin_sub hUv hU
    simp only [Value.substLifetimes, BC.Value.substLifetimes]
    refine .ifThenElseFalse rfl rfl (Multiset.map_le_map hYv) (Multiset.map_le_map hUv)
      (Multiset.map_le_map hUYv) ?_ (noForbidden hiso (forb_sub hX hC) hnf)
      (ih hc hX hC (fin_sub hYv hY) hUv'
        (hid_sub (by simp [Value.hiddenAdt]) (by simp [Value.retained]) hv))
    rw [BC.Value.lifetimes_substLifetimes]
    exact disj hiso hUv' hdisj

end SubstHT

/-! ### The transports of the extended premises -/

/-- An injective map agrees with a permutation on any finite set. -/
theorem SubstHT.exists_perm_agree {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (S : Finset Lifetime) : ∃ π : Equiv.Perm Lifetime, ∀ x ∈ S, π x = σ x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S ha ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨π.trans (Equiv.swap (π a) (σ a)), fun x hx => ?_⟩
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hx with rfl | hx
    case inl => exact Equiv.swap_apply_left _ _
    case inr =>
      have hxa : x ≠ a := fun he => ha (he ▸ hx)
      rw [hπ x hx]
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [← hπ x hx]
        exact fun he => hxa (π.injective he)
      · exact fun he => hxa (hσ he)

/-- Renaming a lifetime context only depends on the renaming of its lifetimes. -/
theorem SubstHT.lftCtx_congr {σ σ' : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (h : ∀ x ∈ Γ.lifetimes, σ x = σ' x) :
    BC.LftCtx.substLifetimes σ Γ = BC.LftCtx.substLifetimes σ' Γ :=
  (BC.LftCtx.substLifetimes_congr_live fun x hx =>
    (h x (BC.LftCtx.mem_lifetimes_of_live hx)).symm).symm

/-- The lifetimes of an extended context, an index, a mode and an optional lifetime. -/
noncomputable def SubstHT.ctxLfts (Γ : BC.ExtLftCtx) (Α : BC.LftSet) (m : BC.ExtSubtypeMode)
    (μ : Option Lifetime) : Finset Lifetime :=
  Γ.ctx.lifetimes ∪ Γ.exists ∪ Γ.consumed ∪ Α.biUnion (fun β => β.toList.toFinset) ∪
    (match m with
      | .sharedExists r => r.toList.toFinset
      | _ => ∅) ∪ μ.toList.toFinset

theorem SubstHT.congr_parts {σ : Lifetime → Lifetime} {π : Lifetime → Lifetime}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {μ : Option Lifetime}
    (hπ : ∀ x ∈ SubstHT.ctxLfts Γ Α m μ, π x = σ x) :
    Γ.substLifetimes π = Γ.substLifetimes σ ∧
      Α.image (Option.map π) = Α.image (Option.map σ) ∧
      m.substLifetimes π = m.substLifetimes σ ∧ μ.map π = μ.map σ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [BC.ExtLftCtx.substLifetimes, BC.ExtLftCtx.mk.injEq]
    refine ⟨SubstHT.lftCtx_congr fun x hx => hπ x (by simp [SubstHT.ctxLfts, hx]),
      Finset.image_congr fun x hx => hπ x (by simp [SubstHT.ctxLfts, Finset.mem_coe.mp hx]),
      Finset.image_congr fun x hx => hπ x (by simp [SubstHT.ctxLfts, Finset.mem_coe.mp hx])⟩
  · refine Finset.image_congr fun β hβ => ?_
    rcases β with _ | x
    case none => rfl
    case some =>
      have hx : x ∈ Α.biUnion (fun β => β.toList.toFinset) :=
        Finset.mem_biUnion.mpr ⟨some x, Finset.mem_coe.mp hβ, by simp⟩
      simp only [Option.map_some, hπ x (by simp only [SubstHT.ctxLfts, Finset.mem_union]; tauto)]
  · cases m with
    | regular => rfl
    | fnptr => rfl
    | sharedStrict => rfl
    | sharedExists r =>
      rcases r with _ | x
      case none => rfl
      case some =>
        simp only [BC.ExtSubtypeMode.substLifetimes, Option.map_some,
          hπ x (by simp [SubstHT.ctxLfts])]
  · rcases μ with _ | x
    case none => rfl
    case some => simp only [Option.map_some, hπ x (by simp [SubstHT.ctxLfts])]

/-- **The transport of the extended premises along an injective map**: through a permutation
    agreeing with it on the lifetimes of the derivation's conclusion
    (`BC.ExtSubtype.substLifetimes`). -/
theorem ExtTransport.of_injective {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {σ : Lifetime → Lifetime}
    (hσ : Function.Injective σ) (H : Finset Lifetime) : ExtTransport D Δ σ H where
  sub := by
    intro Γ _ _ Α m τ τ' h
    obtain ⟨π, hπ⟩ := SubstHT.exists_perm_agree hσ
      (SubstHT.ctxLfts Γ Α m none ∪ τ.allLifetimes ∪ τ'.allLifetimes)
    obtain ⟨hΓ, hΑ, hm, -⟩ := SubstHT.congr_parts (σ := σ) (π := π) (Γ := Γ) (Α := Α) (m := m)
      (μ := none) fun x hx => hπ x (by simp [hx])
    have hr := (BC.ExtSubtype.substLifetimes (D := D) (Δ := Δ) π).1 h
    rw [hΓ, hΑ, hm, BC.Value.substLifetimes_congr τ (fun x hx => hπ x (by simp [hx])),
      BC.Value.substLifetimes_congr τ' (fun x hx => hπ x (by simp [hx]))] at hr
    exact hr
  forget := by
    intro Γ _ _ μ Α inside τ h
    obtain ⟨π, hπ⟩ := SubstHT.exists_perm_agree hσ
      (SubstHT.ctxLfts Γ Α .regular μ ∪ τ.allLifetimes)
    obtain ⟨hΓ, hΑ, -, hμ⟩ := SubstHT.congr_parts (σ := σ) (π := π) (Γ := Γ) (Α := Α)
      (m := .regular) (μ := μ) fun x hx => hπ x (by simp [hx])
    have hr := (BC.ExtSubtype.substLifetimes (D := D) (Δ := Δ) π).2 h
    rw [hΓ, hΑ, hμ, BC.Value.substLifetimes_congr τ (fun x hx => hπ x (by simp [hx]))] at hr
    exact hr

/-- A substitution moving one lifetime, identifying no lifetime with one of `H`, fixes `H`
    and sends no other lifetime into it. -/
theorem LftFixIso.of_collapse {σ : Lifetime → Lifetime} {H : Finset Lifetime} {α : Lifetime}
    (hfixed : ∀ α' ≠ α, σ α' = α') (hiso : LftIsoOn σ H) : LftFixIso σ H := by
  intro x hx
  by_cases hxα : x = α
  case neg => exact hfixed x hxα
  case pos =>
    subst hxα
    by_contra hne
    have hσσ : σ (σ x) = σ x := hfixed (σ x) hne
    rcases hx with hx | hx
    · exact hne (hiso (σ x) x hx hσσ)
    · exact hne (hiso x (σ x) hx hσσ.symm).symm

/-- **The transport of the extended premises along a collapse** fixing `H` and sending no
    other lifetime into it (`BC.ExtSubtype.substFix`). -/
theorem ExtTransport.of_fixIso {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {σ : Lifetime → Lifetime}
    {H : Finset Lifetime} {α : Lifetime} (hfixed : ∀ α' ≠ α, σ α' = α')
    (hF : LftFixIso σ H) : ExtTransport D Δ σ H where
  sub := by
    intro Γ hc hFΓ Α m τ τ' h
    have hFix := hF.mono hFΓ
    have h' := BC.ExtSubtype.substFix (LftSubstCompat.cofin_of_fixed hfixed) (hc := hc) hFix h
    have e : Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx) = Γ.substLifetimes σ := by
      simp only [BC.ExtLftCtx.withLftCtx, BC.ExtLftCtx.substLifetimes, hc.tight_eq,
        hFix.image_eq (Finset.subset_union_left (s₂ := Γ.consumed)),
        hFix.image_eq (Finset.subset_union_right (s₁ := Γ.exists))]
    rwa [e] at h'
  forget := by
    intro Γ hc hFΓ μ Α inside τ h
    have hFix := hF.mono hFΓ
    have h' := BC.ExtForgettable.substFix (LftSubstCompat.cofin_of_fixed hfixed) (hc := hc)
      hFix h
    have e : Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx) = Γ.substLifetimes σ := by
      simp only [BC.ExtLftCtx.withLftCtx, BC.ExtLftCtx.substLifetimes, hc.tight_eq,
        hFix.image_eq (Finset.subset_union_left (s₂ := Γ.consumed)),
        hFix.image_eq (Finset.subset_union_right (s₁ := Γ.exists))]
    rwa [e] at h'

/-- The transport of the extended premises along an injective map or a substitution moving
    one lifetime, identifying no lifetime with one of `H`. -/
theorem ExtTransport.of_kind {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {σ : Lifetime → Lifetime}
    {H : Finset Lifetime} (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α')
    (hiso : LftIsoOn σ H) : ExtTransport D Δ σ H := by
  rcases hσ with hinj | ⟨α, hfixed⟩
  case inl => exact .of_injective hinj H
  case inr => exact .of_fixIso hfixed (LftFixIso.of_collapse hfixed hiso)

/-! ### Typing and forgettability in `ext(Γ)` -/

/-- **`has_type` along a lifetime substitution**: an injective map or a substitution moving
    one lifetime, compatible with `Γ`, identifying no lifetime with a hidden one of the
    value. -/
theorem HasType.substLifetimes_kind {D : BC.DeclCtx} {Δ : TyVarCtx} {σ : Lifetime → Lifetime}
    (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α') {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ] {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hiso : LftIsoOn σ v.hiddenOf.toFinset) (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  have h' := SubstHT.hasTypeY (ExtTransport.of_kind hσ hiso) hiso h hc rfl
    (Finset.empty_subset _) subset_rfl subset_rfl subset_rfl
  rw [SubstHT.ctx_ext, ← hc.tight_eq, ← hiso.hiddenOf subset_rfl] at h'
  exact h'

/-- **LLBC^α forgettability in `ext(Γ)` along a lifetime substitution**, as
    `HasType.substLifetimes_kind`. -/
theorem Forgettable₀.substLifetimes_kind {D : BC.DeclCtx} {Δ : TyVarCtx}
    {σ : Lifetime → Lifetime} (hσ : Function.Injective σ ∨ ∃ α, ∀ α' ≠ α, σ α' = α')
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hiso : LftIsoOn σ v.hiddenOf.toFinset) (h : Forgettable₀ D Δ (.ext Γ) Α inside v) :
    Forgettable₀ D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ)) (Α.image (Option.map σ))
      inside (v.substLifetimes σ) := by
  have h' := SubstHT.forgettableU (ExtTransport.of_kind hσ hiso) hiso h hc rfl
    (Finset.empty_subset _) subset_rfl subset_rfl subset_rfl
  rw [SubstHT.ctx_ext, ← hc.tight_eq, ← hiso.hiddenOf subset_rfl, Option.map_none] at h'
  exact h'

end BorrowCheck.LLBCA

end
