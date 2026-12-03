module

public import BorrowCheck.BC.Proofs.VariantsBasic

/-!
# Sets of variants: pointwise relations

Rules relating two sets of variants `V` and `V'` (End-Variants, Subtype-Variants, …) state
that the same variants are present (`lookup V n = none ↔ lookup V' n = none`), that present
variants have the same number of fields, and relate the fields pointwise. The lemmas below
transport a property of every field of `V` to every field of `V'` along such premises.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Transport a property of the fields of `V` to the fields of `V'` along pointwise premises. -/
theorem Variants.forall_of_pointwise {V V' : List (Option (List Ty))} {P Q : Ty → Prop}
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlen : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), P υs[k] → Q υs'[k])
    (hV : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, P υ) :
    ∀ υs', some υs' ∈ V' → ∀ υ ∈ υs', Q υ := by
  intro υs' hυs' υ hυ
  obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
  cases hn : Variants.lookup V n with
  | none => rw [(hnone n).mp hn] at hn'; cases hn'
  | some υs =>
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ
      have hl := hlen n υs υs' ⟨hn, hn'⟩
      exact h n υs υs' ⟨hn, hn'⟩ k (by omega) hk'
        (hV υs (Variants.lookup_mem hn) _ (List.getElem_mem _))

/-- `Variants.forall_of_pointwise` in the converse direction (from `V'` to `V`). -/
theorem Variants.forall_of_pointwise_rev {V V' : List (Option (List Ty))} {P Q : Ty → Prop}
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlen : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), Q υs'[k] → P υs[k])
    (hV' : ∀ υs', some υs' ∈ V' → ∀ υ ∈ υs', Q υ) :
    ∀ υs, some υs ∈ V → ∀ υ ∈ υs, P υ := by
  intro υs hυs υ hυ
  obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
  cases hn' : Variants.lookup V' n with
  | none => rw [(hnone n).mpr hn'] at hn; cases hn
  | some υs' =>
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      have hl := hlen n υs υs' ⟨hn, hn'⟩
      exact h n υs υs' ⟨hn, hn'⟩ k hk (by omega)
        (hV' υs' (Variants.lookup_mem hn') _ (List.getElem_mem _))

/-- A property of every field of a mapped set of variants. -/
theorem Variants.forall_map_optMap_of {f : Ty → Ty} {V : List (Option (List Ty))}
    {P Q : Ty → Prop} (hf : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, P υ → Q (f υ))
    (hV : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, P υ) :
    ∀ υs, some υs ∈ V.map (Option.map (List.map f)) → ∀ υ ∈ υs, Q υ :=
  Variants.forall_mem_map_optMap.mpr fun υs hυs υ hυ => hf υs hυs υ hυ (hV υs hυs υ hυ)

/-- The lookup of a set of variants at an index below its length. -/
theorem Variants.lookup_of_lt {V : List (Option (List Ty))} {n : Nat} (h : n < V.length) :
    Variants.lookup V n = V[n] := by
  simp [Variants.lookup, List.getElem?_eq_getElem h]

/-- Two sets of variants with the same present variants, whose fields have the same
    images under `f` pointwise, have the same image under `f`. -/
theorem Variants.map_optMap_eq_of_pointwise {V V' : List (Option (List Ty))} {f : Ty → Ty}
    (hlen : V.length = V'.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), f υs[k] = f υs'[k]) :
    V.map (Option.map (List.map f)) = V'.map (Option.map (List.map f)) := by
  refine List.ext_getElem (by simp [hlen]) fun n h₁ h₂ => ?_
  simp only [List.length_map] at h₁ h₂
  have hl := Variants.lookup_of_lt h₁
  have hl' := Variants.lookup_of_lt h₂
  simp only [List.getElem_map]
  cases hv : V[n] with
  | none =>
      rw [hv] at hl
      rw [(hnone n).mp hl] at hl'
      rw [← hl']
  | some υs =>
      rw [hv] at hl
      cases hv' : V'[n] with
      | none =>
          rw [hv'] at hl'
          rw [(hnone n).mpr hl'] at hl
          cases hl
      | some υs' =>
          rw [hv'] at hl'
          have hlenk := hlenυ n υs υs' hl hl'
          simp only [Option.map_some, Option.some.injEq]
          refine List.ext_getElem (by simp [hlenk]) fun k hk hk' => ?_
          simp only [List.getElem_map]
          exact h n υs υs' hl hl' k (by simpa using hk) (by simpa using hk')

theorem Variants.lookup_set_self {V : List (Option (List Ty))} {n : Nat} {x : Option (List Ty)}
    (h : n < V.length) : Variants.lookup (V.set n x) n = x := by
  simp [Variants.lookup, h]

/-- Setting a present variant inside the bounds makes the set non-empty. -/
theorem Variants.exists_ne_none_set {V : List (Option (List Ty))} {n : Nat} {xs : List Ty}
    (h : n < V.length) : ∃ m, Variants.lookup (V.set n (some xs)) m ≠ none :=
  ⟨n, by simp [Variants.lookup_set_self h]⟩

theorem Variants.lookup_set_ne {V : List (Option (List Ty))} {n m : Nat} {x : Option (List Ty)}
    (h : m ≠ n) : Variants.lookup (V.set n x) m = Variants.lookup V m := by
  simp only [Variants.lookup, List.getElem?_set_ne (Ne.symm h)]

theorem Variants.mem_of_mem_set {V : List (Option (List Ty))} {n : Nat} {x : Option (List Ty)}
    {υs : List Ty} (h : some υs ∈ V.set n x) : some υs ∈ V ∨ x = some υs :=
  (List.mem_or_eq_of_mem_set h).imp id Eq.symm

/-- A family of existentials over the fields of the variants of a set of variants yields a
    set of variants of witnesses (as `SnapErasure.exists_variants`; public copy of the private
    `Variants.exists_choice` of `StrongEnd/Transport`). -/
theorem Variants.exists_pointwise_choice {P : Nat → Nat → Ty → Prop} :
    ∀ {V : List (Option (List Ty))},
    (∀ n υs, Variants.lookup V n = some υs → ∀ k, k < υs.length → ∃ y, P n k y) →
    ∃ W : List (Option (List Ty)), W.length = V.length ∧
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup W n = none) ∧
      ∀ n υs ws, Variants.lookup V n = some υs → Variants.lookup W n = some ws →
        ws.length = υs.length ∧ ∀ k (hk : k < ws.length), P n k ws[k] := by
  intro V
  induction V generalizing P with
  | nil =>
      intro _
      exact ⟨[], rfl, fun n => by simp [Variants.lookup], fun n υs ws h => by
        simp [Variants.lookup] at h⟩
  | cons o V ih =>
      intro h
      obtain ⟨W, hW, hnone, hP⟩ := ih (P := fun n k y => P (n + 1) k y)
        (fun n υs hn k hk => h (n + 1) υs (by simpa [Variants.lookup] using hn) k hk)
      cases o with
      | none =>
          refine ⟨none :: W, by simp [hW], fun n => ?_, fun n υs ws h₁ h₂ => ?_⟩
          · cases n with
            | zero => simp [Variants.lookup]
            | succ n => simpa [Variants.lookup] using hnone n
          · cases n with
            | zero => simp [Variants.lookup] at h₁
            | succ n =>
                exact hP n υs ws (by simpa [Variants.lookup] using h₁)
                  (by simpa [Variants.lookup] using h₂)
      | some υs₀ =>
          have hc : ∀ k, k < υs₀.length → ∃ y, P 0 k y :=
            fun k hk => h 0 υs₀ (by simp [Variants.lookup]) k hk
          refine ⟨some (List.ofFn fun k : Fin υs₀.length => Classical.choose (hc k k.2)) :: W,
            by simp [hW], fun n => ?_, fun n υs ws h₁ h₂ => ?_⟩
          · cases n with
            | zero => simp [Variants.lookup]
            | succ n => simpa [Variants.lookup] using hnone n
          · cases n with
            | zero =>
                simp only [Variants.lookup, List.getElem?_cons_zero, Option.join_some,
                  Option.some.injEq] at h₁ h₂
                subst h₁ h₂
                refine ⟨by simp, fun k hk => ?_⟩
                simp only [List.getElem_ofFn]
                exact Classical.choose_spec (hc k (by simpa using hk))
            | succ n =>
                exact hP n υs ws (by simpa [Variants.lookup] using h₁)
                  (by simpa [Variants.lookup] using h₂)

end BorrowCheck.BC

end
