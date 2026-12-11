module

public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.ProtW

/-!
# Renaming of hidden lifetimes (`ρ · v`, `ρ · Ω`)

The renaming `ρ · v` of `doc/Proofs/llbca.typ` (§ Self-referential values) maps the lifetimes
of `v` outside the layout annotations. A reveal (Reorg-Unfold, Eval-Match) applies it to the
whole environment. This file shows that the lifetimes BC sees in `ρ · v`, and its initial
lifetimes `init_lfts`, are the images of those of `v`; so a renaming that only moves hidden
lifetimes keeps the *outer frames are frozen* invariant (`outer_frozen`), given `hidden_wf` and
`hidden_pinned`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem foldl_lifetimes_image (ρ : Lifetime → Lifetime) (f : BC.Ty → BC.Ty)
    (τs : List BC.Ty) (ih : ∀ τ ∈ τs, (f τ).lifetimes = τ.lifetimes.image ρ) :
    (τs.map f).foldl (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) ∅ =
      (τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) ∅).image ρ := by
  have gen : ∀ (τs : List BC.Ty) (acc : Finset Lifetime),
      (∀ τ ∈ τs, (f τ).lifetimes = τ.lifetimes.image ρ) →
      (τs.map f).foldl (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes)
          (acc.image ρ) =
        (τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) acc).image ρ := by
    intro τs
    induction τs with
    | nil => intro acc _; rfl
    | cons τ τs ihs =>
        intro acc h
        simp only [List.map_cons, List.foldl_cons]
        rw [h τ (List.mem_cons_self ..), ← Finset.image_union]
        exact ihs _ (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ'))
  simpa using gen τs ∅ ih

/-- The lifetimes of `ρ · τ` on a BC type are the images of those of `τ` (`Value.lifetimes`
    ignores the layout annotations, which `ρ · τ` leaves unchanged). -/
theorem renameBC_lifetimes (ρ : Lifetime → Lifetime) (τ : BC.Ty) :
    (renameBC ρ τ).lifetimes = τ.lifetimes.image ρ := by
  unfold renameBC
  induction τ using BC.Ty.induct with
  | lit => simp [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes]
  | var => simp [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes]
  | symbolic => simp [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes]
  | bot => simp [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes]
  | tuple τs ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes]
      exact foldl_lifetimes_image ρ _ τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ihp, ihc,
        BC.LftVar.mapFree_map, BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | shrBorrow α τ ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ih,
        BC.LftVar.mapFree_map, BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | mutLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ih,
        BC.LftVar.mapFree_map, BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | shrLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ih,
        BC.LftVar.mapFree_map, BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ihp, ihc, ihf,
        BC.LftVar.mapFree_map, BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ihp, ihf,
        BC.LftVar.mapFree_map, BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | box τ ih => simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes]
      exact foldl_lifetimes_image ρ _ υs ihυ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, ih₀, ih₁,
        Finset.image_union]
  | adt T αs τs ih =>
      have hfree : ∀ α : Option BC.LftVar,
          (BC.LftVar.toFree? (BC.LftVar.mapFree (Option.map ρ) α)).toList =
            (BC.LftVar.toFree? α).toList.map ρ := by
        rintro (_ | ⟨a⟩ | b)
        · rfl
        · rfl
        · rfl
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, Finset.image_union,
        foldl_lifetimes_image ρ _ τs ih]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, hx⟩
        rw [hfree] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨y, ⟨α, hα, hy⟩, rfl⟩
      · rintro ⟨y, ⟨α, hα, hy⟩, rfl⟩
        exact ⟨_, ⟨α, hα, rfl⟩, by rw [hfree]; exact List.mem_map_of_mem hy⟩
  | fnPtr n C τs τ ihs ih =>
      have hC : BC.LftVarConstraint.mapFree (Option.map ρ) C =
          BC.LftVarConstraint.substLifetimes ρ C := by
        simp [BC.LftVarConstraint.mapFree, BC.LftVarConstraint.substLifetimes]
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.lifetimes, Finset.image_union, ih,
        foldl_lifetimes_image ρ _ τs ihs, hC, BC.LftVarConstraint.lifetimes_substLifetimes]
  | variants T τs V _ ihV =>
      rw [BC.Ty.mapOptLifetimesNoLayout_variants]
      ext x
      simp only [BC.Ty.mem_lifetimes_variants, Finset.mem_image]
      constructor
      · rintro ⟨υs', hυs', υ', hυ', hx⟩
        obtain ⟨o, ho, he⟩ := List.mem_map.mp hυs'
        obtain ⟨υs, rfl, rfl⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        rw [ihV υs ho υ hυ, Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, ⟨υs, ho, υ, hυ, hy⟩, rfl⟩
      · rintro ⟨y, ⟨υs, ho, υ, hυ, hy⟩, rfl⟩
        refine ⟨υs.map (BC.Ty.mapOptLifetimesNoLayout (Option.map ρ)),
          List.mem_map.mpr ⟨some υs, ho, rfl⟩, _, List.mem_map_of_mem hυ, ?_⟩
        rw [ihV υs ho υ hυ]
        exact Finset.mem_image_of_mem ρ hy

theorem latestFuture_renameBC (ρ : Lifetime → Lifetime) :
    ∀ (τ_f : BC.Ty) (τs : List BC.Ty),
      latestFuture (renameBC ρ τ_f) (τs.map (renameBC ρ)) = renameBC ρ (latestFuture τ_f τs)
  | _, [] => rfl
  | _, τ :: τs => latestFuture_renameBC ρ τ τs

private theorem option_map_toFinset (ρ : Lifetime → Lifetime) (o : Option Lifetime) :
    (Option.map ρ o).toList.toFinset = o.toList.toFinset.image ρ := by
  cases o with
  | none => rfl
  | some a => simp

attribute [local simp] option_map_toFinset

private theorem rename_variants_eq (ρ : Lifetime → Lifetime) (T : String) (n : Nat)
    (τs : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))) :
    (Value.variants T n τs vs V).rename ρ =
      .variants T n τs (vs.map (Value.rename ρ)) (V.map (Option.map (List.map (renameBC ρ)))) := by
  simp only [Value.rename, Value.variants.injEq, true_and]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some υs => rfl

/-- The lifetimes of the BC view of a renamed set of variants: the other variants are renamed by
    `renameBC`, the actual one is given by its (renamed) fields `X'`. -/
private theorem variants_set_lifetimes_rename (ρ : Lifetime → Lifetime) (T : String)
    (τs : List BC.Ty) (V : List (Option (List BC.Ty))) (n : Nat) (X X' : List BC.Ty)
    (hX : ∀ x, (∃ υ ∈ X', x ∈ υ.lifetimes) ↔ ∃ y, (∃ υ ∈ X, y ∈ υ.lifetimes) ∧ ρ y = x) :
    (BC.Ty.variants T τs ((V.map (Option.map (List.map (renameBC ρ)))).set n (some X'))).lifetimes
      = (BC.Ty.variants T τs (V.set n (some X))).lifetimes.image ρ := by
  ext x
  simp only [BC.Ty.mem_lifetimes_variants, Finset.mem_image]
  constructor
  · rintro ⟨υs', hυs', υ', hυ', hx⟩
    obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs'
    by_cases hmn : m = n
    · subst hmn
      rw [List.getElem_set_self] at he
      cases he
      obtain ⟨y, ⟨υ, hυ, hy⟩, rfl⟩ := (hX x).mp ⟨υ', hυ', hx⟩
      exact ⟨y, ⟨X, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, List.getElem_set_self ..⟩,
        υ, hυ, hy⟩, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hmn), List.getElem_map] at he
      have hm' : m < V.length := by simpa using hm
      obtain ⟨υs, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      rw [renameBC_lifetimes, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨y, ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm', ?_⟩, υ, hυ, hy⟩, rfl⟩
      rw [List.getElem_set_ne (Ne.symm hmn)]
      exact he₀
  · rintro ⟨y, ⟨υs, hυs, υ, hυ, hy⟩, rfl⟩
    obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
    by_cases hmn : m = n
    · subst hmn
      rw [List.getElem_set_self] at he
      cases he
      obtain ⟨υ', hυ', hx⟩ := (hX (ρ y)).mpr ⟨y, ⟨υ, hυ, hy⟩, rfl⟩
      exact ⟨X', List.mem_iff_getElem.mpr ⟨m, by simpa using hm, List.getElem_set_self ..⟩,
        υ', hυ', hx⟩
    · rw [List.getElem_set_ne (Ne.symm hmn)] at he
      have hm' : m < V.length := by simpa using hm
      refine ⟨υs.map (renameBC ρ), List.mem_iff_getElem.mpr ⟨m, by simpa using hm', ?_⟩,
        renameBC ρ υ, List.mem_map_of_mem hυ, ?_⟩
      · rw [List.getElem_set_ne (Ne.symm hmn), List.getElem_map, he]
        rfl
      · rw [renameBC_lifetimes]
        exact Finset.mem_image_of_mem ρ hy

mutual
/-- The initial lifetimes of `ρ · v` are the images of those of `v`. -/
theorem Value.initLfts_rename (ρ : Lifetime → Lifetime) :
    ∀ (v : Value), (v.rename ρ).initLfts = v.initLfts.image ρ
  | .lit .. | .var .. | .deadMutBorrow _ _ _ _ _ none | .deadMutBorrow _ _ _ _ _ (some _)
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .activatedResBorrow .. | .activatedResLoan ..
  | .fnPtr .. => by
      simp [Value.rename, Value.initLfts]
  | .bot none _ | .bot (some _) _ => by
      simp [Value.rename, Value.initLfts]
  | .mutLoan .. | .virtualMutLoan .. | .cyclicResLoan .. => by
      simp [Value.rename, Value.initLfts]
  | .mutBorrow _ _ _ _ _ v => by
      simp [Value.rename, Value.initLfts, Value.initLfts_rename ρ v]
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v | .ifThenElse _ _ v _ _ => by
      simp [Value.rename, Value.initLfts, Value.initLfts_rename ρ v]
  | .shrBorrow _ _ _ α _ => by
      cases α with
      | none => simp [Value.rename, Value.initLfts]
      | some a => simp [Value.rename, Value.initLfts]
  | .resBorrow _ _ _ _ _ _ _ β _ _ => by
      cases β with
      | none => simp [Value.rename, Value.initLfts]
      | some b => simp [Value.rename, Value.initLfts, Finset.image_insert]
  | .cyclicResBorrow _ _ _ β _ _ _ _ => by
      cases β with
      | none => simp [Value.rename, Value.initLfts]
      | some b => simp [Value.rename, Value.initLfts]
  | .resLoan res _ _ _ _ v _ _ _ _ _ => by
      cases res with
      | false => simp [Value.rename, Value.initLfts, Finset.image_insert]
      | true => simp [Value.rename, Value.initLfts, Value.initLfts_rename ρ v,
          Finset.image_insert]
  | .tuple vs => by
      simp only [Value.rename, Value.initLfts, Values.initLfts_rename ρ vs]
  | .variants _ n _ vs V => by
      simp only [Value.rename, Value.initLfts, Values.initLfts_rename ρ vs, List.length_map]
      split
      · rfl
      · simp
  | .adt _ _ cons αs? _ vs _ _ _ => by
      cases cons with
      | false => simp [Value.rename, Value.initLfts]
      | true =>
          cases αs? with
          | none => simp only [Value.rename, Value.initLfts, Values.initLfts_rename ρ vs]
          | some αs => simp only [Value.rename, Value.initLfts, Values.initLfts_rename ρ vs]

theorem Values.initLfts_rename (ρ : Lifetime → Lifetime) :
    ∀ (vs : List Value), Values.initLfts (vs.map (Value.rename ρ)) =
      (Values.initLfts vs).image ρ
  | [] => by simp [Values.initLfts]
  | v :: vs => by
      simp only [List.map_cons, Values.initLfts, Value.initLfts_rename ρ v,
        Values.initLfts_rename ρ vs, Finset.image_union]
end

mutual
/-- The lifetimes BC sees in `ρ · v` are the images of those it sees in `v`. -/
theorem Value.toBC_lifetimes_rename (ρ : Lifetime → Lifetime) :
    ∀ (v : Value), (v.rename ρ).toBC.lifetimes = v.toBC.lifetimes.image ρ
  | .lit q _ => by
      rcases q with _ | ⟨s, _ | _⟩
      · simp [Value.rename, Value.toBC, BC.Ty.lifetimes]
      · simp [Value.rename, Value.toBC, BC.Ty.lifetimes]
      · simp [Value.rename, Value.toBC, BC.Ty.lifetimes]
  | .var .. => by simp [Value.rename, Value.toBC, BC.Ty.lifetimes]
  | .tuple vs => by
      have h := Values.toBC_lifetimes_rename ρ ∅ vs
      rw [Finset.image_empty] at h
      simpa only [Value.rename, Value.toBC, BC.Ty.lifetimes] using h
  | .variants T n τs vs V => by
      have h := Values.toBC_lifetimes_rename ρ ∅ vs
      rw [Finset.image_empty] at h
      rw [rename_variants_eq]
      simp only [Value.toBC]
      refine variants_set_lifetimes_rename ρ T τs V n _ _ fun x => ?_
      have hx := congrArg (x ∈ ·) h
      simp only [BC.Tys.mem_foldl_union_iff, Finset.mem_image,
        Finset.notMem_empty, false_or, eq_iff_iff] at hx
      exact hx
  | .mutLoan vis .. => by
      cases vis with
      | false => simp [Value.rename, Value.toBC, latestFuture_renameBC, renameBC_lifetimes]
      | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
          renameBC_lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | .mutBorrow _ _ α _ _ v => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes,
        Value.toBC_lifetimes_rename ρ v, Finset.image_union]
  | .deadMutBorrow _ _ _ _ _ none | .deadMutBorrow _ _ _ _ _ (some _) => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes, Finset.image_union]
  | .cyclicMutLoan vis .. => by
      cases vis with
      | false => simp [Value.rename, Value.toBC, latestFuture_renameBC, renameBC_lifetimes]
      | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
          renameBC_lifetimes, Finset.image_union]
  | .cyclicMutBorrow .. => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes, Finset.image_union]
  | .pinnedMutBorrow .. => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes, Finset.image_union]
  | .virtualMutLoan .. => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
        renameBC_lifetimes]
  | .fakeMutLoan _ v => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, Value.toBC_lifetimes_rename ρ v,
        Finset.image_union]
  | .shrLoan vis _ _ v => by
      cases vis with
      | false => simp [Value.rename, Value.toBC, Value.toBC_lifetimes_rename ρ v]
      | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes,
          Value.toBC_lifetimes_rename ρ v, Finset.image_union]
  | .shrBorrow .. => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes, Finset.image_union]
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes, Finset.image_union]
  | .resBorrow res .. => by
      cases res with
      | false => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
          renameBC_lifetimes, Finset.image_union]
      | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
          renameBC_lifetimes, Finset.image_union]
  | .activatedResBorrow .. => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes, Finset.image_union]
  | .cyclicResBorrow .. => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
        renameBC_lifetimes, Finset.image_union]
  | .resLoan res _ _ _ _ v vis .. => by
      cases res with
      | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
          renameBC_lifetimes, Value.toBC_lifetimes_rename ρ v, Finset.image_union]
      | false =>
          cases vis with
          | false => simp [Value.rename, Value.toBC, latestFuture_renameBC, renameBC_lifetimes]
          | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
              renameBC_lifetimes, Finset.image_union]
  | .activatedResLoan .. => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes, Finset.image_union]
  | .cyclicResLoan vis .. => by
      cases vis with
      | false => simp [Value.rename, Value.toBC, latestFuture_renameBC, renameBC_lifetimes]
      | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, latestFuture_renameBC,
          renameBC_lifetimes]
  | .box v => by
      simp [Value.rename, Value.toBC, BC.Ty.lifetimes, Value.toBC_lifetimes_rename ρ v]
  | .adt _ _ cons αs? τs vs _ _ _ => by
      cases cons with
      | true =>
          have h := Values.toBC_lifetimes_rename ρ ∅ vs
          rw [Finset.image_empty] at h
          cases αs? with
          | none => simpa only [Value.rename, Value.toBC, BC.Ty.lifetimes] using h
          | some hd =>
              obtain ⟨αs, θ₀⟩ := hd
              simpa only [Value.rename, Value.toBC, BC.Ty.lifetimes] using h
      | false =>
          cases αs? with
          | none =>
              simp only [Value.rename, Option.map_none, Value.toBC, BC.Ty.lifetimes,
                foldl_lifetimes_image ρ (renameBC ρ) τs (fun τ _ => renameBC_lifetimes ρ τ)]
              simp
          | some hd =>
              obtain ⟨αs, θ₀⟩ := hd
              simp only [Value.rename, Option.map_some, Value.toBC, BC.Ty.lifetimes,
                foldl_lifetimes_image ρ (renameBC ρ) τs (fun τ _ => renameBC_lifetimes ρ τ),
                Finset.image_union]
              congr 1
              ext x
              simp [List.mem_flatMap]
  | .bot o _ => by
      cases o with
      | none => simp [Value.rename, Value.toBC, BC.Ty.lifetimes]
      | some u => simp [Value.rename, Value.toBC, BC.Ty.lifetimes]
  | .fnPtr .. => by
      simp [Value.rename, Value.toBC, renameBC_lifetimes]
  | .ifThenElse _ b v _ _ => by
      cases b with
      | false => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes,
          Value.toBC_lifetimes_rename ρ v, Finset.image_union]
      | true => simp [Value.rename, Value.toBC, BC.Ty.lifetimes, renameBC_lifetimes,
          Value.toBC_lifetimes_rename ρ v, Finset.image_union]

theorem Values.toBC_lifetimes_rename (ρ : Lifetime → Lifetime) (acc : Finset Lifetime) :
    ∀ (vs : List Value),
      ((vs.map (Value.rename ρ)).map Value.toBC).foldl
          (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) (acc.image ρ) =
        ((vs.map Value.toBC).foldl
          (fun (acc : Finset Lifetime) (τ : BC.Ty) => acc ∪ τ.lifetimes) acc).image ρ
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, List.foldl_cons]
      rw [Value.toBC_lifetimes_rename ρ v, ← Finset.image_union]
      exact Values.toBC_lifetimes_rename ρ _ vs
end

theorem Env.bindings_rename (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).bindings = Ω.bindings.map (fun p => (p.1, p.2.rename ρ)) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v => exact congrArg (List.cons (b, v.rename ρ)) ih

theorem Env.outFrames_rename (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).outFrames = Ω.outFrames.rename ρ := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

/-- **A renaming of hidden lifetimes keeps the outer frames frozen** (the frame transport of a
    reveal in a callee: Reorg-Unfold, and Eval-Match on a declaration with existential
    lifetimes). The positive `outer_frozen` only constrains the lifetimes BC sees in the named
    bindings of the outer frames and their initial lifetimes `init_lfts`. `hidden_wf` keeps the
    hidden lifetimes out of the former; the latter are frozen, hence live, hence not hidden, so a
    renaming that only moves hidden lifetimes fixes both. -/
theorem Env.OuterFramesFrozen.reveal_selfref {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {ρ : Lifetime → Lifetime} (h : Env.OuterFramesFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hρ : ∀ a, a ∉ Ω.hidden → ρ a = a) (hfrozen : Γ'.frozen = Γ.frozen)
    (hout : Ω'.outFrames = (Ω.rename ρ).outFrames) :
    Env.OuterFramesFrozen Γ' Ω' := by
  intro x v' hm
  rw [hout, Env.outFrames_rename, Env.bindings_rename] at hm
  obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hmem := Env.mem_bindings_of_mem_outFrames hv
  have h0 := h x v hv
  rw [hfrozen, Value.toBC_lifetimes_rename, Value.initLfts_rename]
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have hyh : y ∉ Ω.hidden := fun hh => by
      have hi : y ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hy⟩
      rw [hhw.2.2.1 x v hmem] at hi
      exact Finset.notMem_empty y hi
    rw [hρ y hyh]
    exact h0 (Finset.mem_union_left _ hy)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have hyh : y ∉ Ω.hidden := fun hh => by
      have hi : y ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh,
          BC.LftCtx.live_sub_lifetimes _ _ (Γ.frozenLive (h0 (Finset.mem_union_right _ hy)))⟩
      rw [hhw.2.1] at hi
      exact Finset.notMem_empty y hi
    rw [hρ y hyh]
    exact h0 (Finset.mem_union_right _ hy)

end BorrowCheck.LLBCA
