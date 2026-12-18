module

public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Basic

/-!
# Instantiating a declaration under a function-pointer binder

The premises of `Subtype-FnPtr` compare the components of two function
pointers *opened* at fresh lifetimes `β⃗`. To instantiate a declaration's
binders inside such a premise, the substitution has to commute with the
opening. It does, provided the fresh `β⃗` are themselves treated as extra
binders of the declaration, instantiated by themselves: `T_d⁺ := T_d` with the
extra lifetimes `β⃗`, and `αs⁺ := αs` (padded to the declaration's arity)
followed by `β⃗`.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The declaration `T_d` with the extra lifetime binders `βs`. -/
def TypeDecl.extendLfts (T_d : TypeDecl) (βs : List Lifetime) : TypeDecl :=
  { T_d with lifetimes := T_d.lifetimes ++ βs.map (fun β => (⟨β, .invariant⟩ : LftBinder)) }

/-- The arguments `αs` (padded to the arity of `T_d`) followed by the extra
    lifetimes `βs` instantiated by themselves. -/
def TypeDecl.extendArgs (T_d : TypeDecl) (αs : List (Option LftVar))
    (βs : List Lifetime) : List (Option LftVar) :=
  (List.range T_d.lifetimes.length).map (fun i => (αs[i]?).getD none) ++
    βs.map (fun β => some (.free β))

theorem TypeDecl.extendLfts_tyArg {T_d : TypeDecl} {βs : List Lifetime}
    {τs : List Ty} {a : String} :
    (T_d.extendLfts βs).tyArg τs a = T_d.tyArg τs a := rfl

private theorem TypeDecl.findIdx?_eq_none_of_not_bound {T_d : TypeDecl} {γ : Lifetime}
    (hγ : γ ∉ T_d.boundLifetimes) :
    T_d.lifetimes.findIdx? (fun b => b.name = γ) = none := by
  simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not]
  intro b hb heq
  exact hγ (by simpa [TypeDecl.boundLifetimes] using ⟨b, hb, heq⟩)

theorem TypeDecl.lftArg_extend_of_bound {T_d : TypeDecl} {αs : List (Option LftVar)}
    {βs : List Lifetime} {γ : Lifetime} (hγ : γ ∈ T_d.boundLifetimes) :
    (T_d.extendLfts βs).lftArg (T_d.extendArgs αs βs) γ = T_d.lftArg αs γ := by
  have hm : ∃ b ∈ T_d.lifetimes, b.name = γ := by simpa [TypeDecl.boundLifetimes] using hγ
  obtain ⟨i, hi⟩ : ∃ i, T_d.lifetimes.findIdx? (fun b => b.name = γ) = some i := by
    cases h : T_d.lifetimes.findIdx? (fun b => b.name = γ) with
    | none =>
        simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not] at h
        obtain ⟨b, hb, rfl⟩ := hm
        exact absurd rfl (h b hb)
    | some i => exact ⟨i, rfl⟩
  have hilt : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp hi).1
  simp only [TypeDecl.lftArg, TypeDecl.extendLfts, List.findIdx?_append, hi]
  simp [TypeDecl.extendArgs, List.getElem?_append_left, hilt]

theorem TypeDecl.lftArg_extend_of_fresh {T_d : TypeDecl} {αs : List (Option LftVar)}
    {βs : List Lifetime} {γ : Lifetime} (hγ : γ ∉ T_d.boundLifetimes) (hβ : γ ∈ βs) :
    (T_d.extendLfts βs).lftArg (T_d.extendArgs αs βs) γ = some (.free γ) := by
  have hn := TypeDecl.findIdx?_eq_none_of_not_bound hγ
  obtain ⟨j, hj⟩ : ∃ j, (βs.map (fun β => (⟨β, .invariant⟩ : LftBinder))).findIdx?
      (fun b => b.name = γ) = some j := by
    cases h : (βs.map (fun β => (⟨β, .invariant⟩ : LftBinder))).findIdx?
        (fun b => b.name = γ) with
    | none =>
        simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not, List.mem_map] at h
        exact absurd rfl (h _ ⟨γ, hβ, rfl⟩)
    | some j => exact ⟨j, rfl⟩
  obtain ⟨hjlt, hjname, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  simp only [List.length_map] at hjlt
  simp only [List.getElem_map, decide_eq_true_eq] at hjname
  simp only [TypeDecl.lftArg, TypeDecl.extendLfts, List.findIdx?_append, hn, hj,
    Option.none_or, Option.map_some]
  simp [TypeDecl.extendArgs, List.getElem?_append_right, hjlt, hjname]

theorem TypeDecl.lftArg_extend_none {T_d : TypeDecl} {αs : List (Option LftVar)}
    {βs : List Lifetime} {γ : Lifetime} (hγ : γ ∉ T_d.boundLifetimes) (hβ : γ ∉ βs) :
    (T_d.extendLfts βs).lftArg (T_d.extendArgs αs βs) γ = none := by
  have hn := TypeDecl.findIdx?_eq_none_of_not_bound hγ
  have hj : (βs.map (fun β => (⟨β, .invariant⟩ : LftBinder))).findIdx?
      (fun b => b.name = γ) = none := by
    simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not, List.mem_map]
    rintro _ ⟨β, hβ', rfl⟩ rfl
    exact hβ hβ'
  simp only [TypeDecl.lftArg, TypeDecl.extendLfts, List.findIdx?_append, hn, hj,
    Option.none_or, Option.map_none]

/-- Shifting at the binder `k` leaves no lifetime bound by `k`. -/
theorem LftVar.bind_openLft_map_shift (k : Nat) (bs : List (Option Lifetime))
    (x : Option LftVar) :
    (x.map (LftVar.shift k)).bind (LftVar.open bs k) = x.map (LftVar.shift k) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : k ≤ d
    · simp [LftVar.shift, LftVar.open, hd, show d + 1 ≠ k by omega]
    · simp [LftVar.shift, LftVar.open, hd, show d ≠ k by omega]

/-- Shifting at the binder `k` leaves nothing for opening at `k` to replace. -/
theorem Ty.openLft_shiftLft (bs : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.shiftLft k).open bs k = τ.shiftLft k := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ k, (τ.shiftLft k).open bs k = τ.shiftLft k)
    (motive_2 := fun τs => ∀ k,
      (τs.map (Ty.shiftLft k)).map (Ty.open bs k) = τs.map (Ty.shiftLft k))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ k,
      (υs.map (Ty.shiftLft k)).map (Ty.open bs k) = υs.map (Ty.shiftLft k))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ k,
      (υs.map (Ty.shiftLft k)).map (Ty.open bs k) = υs.map (Ty.shiftLft k))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft, Ty.open]
  case tuple =>
    intro τs ih k
    simp only [Ty.shiftLft, Ty.open, ih k]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Ty.shiftLft, Ty.open, ihp k, ihq k, LftVar.bind_openLft_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih k
    simp only [Ty.shiftLft, Ty.open, ih k, LftVar.bind_openLft_map_shift]
  case box | bot =>
    intros
    rename_i ih k
    simp only [Ty.shiftLft, Ty.open, ih k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Ty.shiftLft, Ty.open, ihp k, ihf k, LftVar.bind_openLft_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [Ty.shiftLft, Ty.open, ihp k, ihq k, ihf k,
      LftVar.bind_openLft_map_shift]
  case adt =>
    intro T αs τs ih k
    simp only [Ty.shiftLft, Ty.open, ih k, List.map_map, Function.comp_def,
      LftVar.bind_openLft_map_shift]
  case cons =>
    intro T n τs υs ih ihυ k
    simp only [Ty.shiftLft, Ty.open, ih k, ihυ k]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [Ty.shiftLft, Ty.open, ihs (k + 1), ih (k + 1),
      LftVarConstraint.shift, LftVarConstraint.open, List.map_map, Function.comp_def,
      LftVar.bind_openLft_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [Ty.shiftLft, Ty.open, ih₀ k, ih₁ k]
  case variants =>
    intro T τs V ih ihV k
    rw [Ty.shiftLft_variants, Ty.open_variants, ih k, Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro υs hυs
    rw [← List.map_map]
    exact ihV υs hυs k
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih k, ihs k]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Shifting the arguments commutes with the extension (the extra lifetimes
    are free). -/
theorem TypeDecl.extendArgs_map_shift (T_d : TypeDecl) (αs : List (Option LftVar))
    (βs : List Lifetime) (c : Nat) :
    (T_d.extendArgs αs βs).map (·.map (LftVar.shift c)) =
      T_d.extendArgs (αs.map (·.map (LftVar.shift c))) βs := by
  simp only [TypeDecl.extendArgs, List.map_append, List.map_map, Function.comp_def,
    Option.map_some, LftVar.shift, List.getElem?_map]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  cases αs[i]? <;> rfl

/-- `TypeDecl.extendArgs` on optional free arguments. -/
def TypeDecl.extendArgsOpt (T_d : TypeDecl) (αs : List (Option Lifetime))
    (βs : List Lifetime) : List (Option Lifetime) :=
  (List.range T_d.lifetimes.length).map (fun i => (αs[i]?).getD none) ++ βs.map some

/-- The extension of optional free arguments is made of optional free
    lifetimes. -/
theorem TypeDecl.extendArgs_map_ofOpt (T_d : TypeDecl) (αs : List (Option Lifetime))
    (βs : List Lifetime) :
    T_d.extendArgs (αs.map LftVar.ofOpt) βs = (T_d.extendArgsOpt αs βs).map LftVar.ofOpt := by
  simp only [TypeDecl.extendArgs, TypeDecl.extendArgsOpt, List.map_append, List.map_map,
    Function.comp_def, List.getElem?_map]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  cases αs[i]? <;> rfl

/-- **Instantiation commutes with opening at fresh lifetimes**, atom case. -/
theorem TypeDecl.substLftVar_openLft_extend {T_d : TypeDecl} {βs : List Lifetime}
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes) (k : Nat) (αs : List (Option LftVar))
    {α : Option LftVar} (hα : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes α) :
    (T_d.substLftVar (αs.map (·.map (LftVar.shift k))) α).bind
        (LftVar.open (βs.map some) k) =
      (T_d.extendLfts βs).substLftVar (T_d.extendArgs (αs.map (·.map (LftVar.shift k))) βs)
        (α.bind (LftVar.open (βs.map some) k)) := by
  rcases α with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · have hγ : γ ∉ βs := fun h => hα γ h (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp only [TypeDecl.substLftVar, Option.bind_some, LftVar.open]
    by_cases hb : γ ∈ T_d.boundLifetimes
    · rw [TypeDecl.lftArg_extend_of_bound hb,
        ← TypeDecl.lftArg_map (f := (·.map (LftVar.shift k))) rfl,
        LftVar.bind_openLft_map_shift]
    · rw [TypeDecl.lftArg_extend_none hb hγ]
      simp only [TypeDecl.lftArg, TypeDecl.findIdx?_eq_none_of_not_bound hb, Option.bind_none]
  · simp only [TypeDecl.substLftVar, Option.bind_some, LftVar.open]
    by_cases hd : d = k
    · simp only [hd, ite_true, List.getElem?_map]
      cases hi : βs[i]? with
      | none => rfl
      | some β =>
          have hβ := List.mem_of_getElem? hi
          simp only [Option.map_some, LftVar.ofOpt,
            TypeDecl.lftArg_extend_of_fresh (hT β hβ) hβ]
    · simp only [hd, ite_false]

/-- The type-argument lookup commutes with mapping the arguments. -/
theorem TypeDecl.tyArg_map_ext {T_d : TypeDecl} {τs : List Ty} {e : Ty → Ty}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

/-- **Instantiation commutes with opening at fresh lifetimes**, constraints. -/
theorem TypeDecl.substConstraints_openLft_extend {T_d : TypeDecl} {βs : List Lifetime}
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes) (k : Nat) (αs : List (Option LftVar))
    {C : List LftVarConstraint} (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.open (βs.map some) k
        (T_d.substConstraints (αs.map (·.map (LftVar.shift k))) C) =
      (T_d.extendLfts βs).substConstraints
        (T_d.extendArgs (αs.map (·.map (LftVar.shift k))) βs)
        (LftVarConstraint.open (βs.map some) k C) := by
  simp only [LftVarConstraint.open, TypeDecl.substConstraints, List.map_map,
    Function.comp_def]
  refine List.map_congr_left (fun c hc => ?_)
  have hs : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes c.shorter := fun β hβ hm =>
    hC β hβ (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩)
  have hl : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes c.longer := fun β hβ hm =>
    hC β hβ (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩)
  rw [TypeDecl.substLftVar_openLft_extend hT k αs hs,
    TypeDecl.substLftVar_openLft_extend hT k αs hl]

private theorem fresh_of {βs : List Lifetime} {X Y : Finset Lifetime}
    (h : ∀ β ∈ βs, β ∉ X) (hs : Y ⊆ X) : ∀ β ∈ βs, β ∉ Y :=
  fun β hβ hm => h β hβ (hs hm)

private theorem fresh_list_full {βs : List Lifetime} {X : Finset Lifetime} {τs : List Ty}
    (h : ∀ β ∈ βs, β ∉ X) (hs : τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ⊆ X) :
    ∀ β ∈ βs, ∀ τ ∈ τs, β ∉ τ.fullLifetimes :=
  fun β hβ _ hτ hm => h β hβ (hs (Tys.mem_foldl_fullLifetimes hτ hm))

/-- **Instantiation commutes with opening at fresh lifetimes.** Instantiating
    `T_d` at the arguments shifted past `k` binders and then opening the binder
    `k` with fresh `β⃗` is opening first and then instantiating the extension of
    `T_d` with `β⃗`, the fresh lifetimes being instantiated by themselves. -/
theorem Ty.substDecl_openLft_extend {T_d : TypeDecl} {βs : List Lifetime}
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes) (τ : Ty) :
    ∀ (k : Nat) (αs : List (Option LftVar)) (ρs : List Ty),
      (∀ β ∈ βs, β ∉ τ.fullLifetimes) →
      (τ.substDecl T_d (αs.map (·.map (LftVar.shift k))) (ρs.map (Ty.shiftLft k))).open
          (βs.map some) k =
        (τ.open (βs.map some) k).substDecl (T_d.extendLfts βs)
          (T_d.extendArgs (αs.map (·.map (LftVar.shift k))) βs) (ρs.map (Ty.shiftLft k)) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (k : Nat) (αs : List (Option LftVar)) (ρs : List Ty),
      (∀ β ∈ βs, β ∉ τ.fullLifetimes) →
      (τ.substDecl T_d (αs.map (·.map (LftVar.shift k))) (ρs.map (Ty.shiftLft k))).open
          (βs.map some) k =
        (τ.open (βs.map some) k).substDecl (T_d.extendLfts βs)
          (T_d.extendArgs (αs.map (·.map (LftVar.shift k))) βs) (ρs.map (Ty.shiftLft k)))
    (motive_2 := fun τs => ∀ (k : Nat) (αs : List (Option LftVar)) (ρs : List Ty),
      (∀ β ∈ βs, ∀ τ ∈ τs, β ∉ τ.fullLifetimes) →
      (τs.map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift k)))
          (ρs.map (Ty.shiftLft k)))).map (Ty.open (βs.map some) k) =
        (τs.map (Ty.open (βs.map some) k)).map (Ty.substDecl (T_d.extendLfts βs)
          (T_d.extendArgs (αs.map (·.map (LftVar.shift k))) βs) (ρs.map (Ty.shiftLft k))))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (k : Nat) (αs : List (Option LftVar))
                            (ρs : List Ty),
      (∀ β ∈ βs, ∀ τ ∈ υs, β ∉ τ.fullLifetimes) →
      (υs.map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift k)))
          (ρs.map (Ty.shiftLft k)))).map (Ty.open (βs.map some) k) =
        (υs.map (Ty.open (βs.map some) k)).map (Ty.substDecl (T_d.extendLfts βs)
          (T_d.extendArgs (αs.map (·.map (LftVar.shift k))) βs) (ρs.map (Ty.shiftLft k))))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (k : Nat) (αs : List (Option LftVar))
                              (ρs : List Ty),
      (∀ β ∈ βs, ∀ τ ∈ υs, β ∉ τ.fullLifetimes) →
      (υs.map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift k)))
          (ρs.map (Ty.shiftLft k)))).map (Ty.open (βs.map some) k) =
        (υs.map (Ty.open (βs.map some) k)).map (Ty.substDecl (T_d.extendLfts βs)
          (T_d.extendArgs (αs.map (·.map (LftVar.shift k))) βs) (ρs.map (Ty.shiftLft k))))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.open]
  case var =>
    intro a k αs ρs _
    simp only [Ty.substDecl, Ty.open, TypeDecl.extendLfts_tyArg,
      TypeDecl.tyArg_map_ext]
    cases T_d.tyArg ρs a with
    | none => simp only [Option.map_none, Option.getD_none, Ty.open]
    | some ρ => simp only [Option.map_some, Option.getD_some, Ty.openLft_shiftLft]
  case tuple =>
    intro τs ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih k αs ρs (fresh_list_full h subset_rfl)]
  case mutBorrow =>
    intro α p q ihp ihq k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [TypeDecl.substLftVar_openLft_extend hT k αs (fresh_of h (by intro x hx; simp [hx])),
      ihp k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihq k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i α p ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [TypeDecl.substLftVar_openLft_extend hT k αs (fresh_of h (by intro x hx; simp [hx])),
      ih k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case box | bot =>
    intros
    rename_i p ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih k αs ρs h]
  case resBorrow =>
    intro α p β f ihp ihf k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [TypeDecl.substLftVar_openLft_extend hT k αs (fresh_of h (by intro x hx; simp [hx])),
      TypeDecl.substLftVar_openLft_extend hT k αs (α := β)
        (fresh_of h (by intro x hx; simp [hx])),
      ihp k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihf k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case resLoan =>
    intro α p q β f ihp ihq ihf k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [TypeDecl.substLftVar_openLft_extend hT k αs (fresh_of h (by intro x hx; simp [hx])),
      TypeDecl.substLftVar_openLft_extend hT k αs (α := β)
        (fresh_of h (by intro x hx; simp [hx])),
      ihp k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihq k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihf k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case adt =>
    intro T γs τs ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih k αs ρs (fresh_list_full h Finset.subset_union_right)]
    congr 1
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left (fun γ hγ => ?_)
    refine TypeDecl.substLftVar_openLft_extend hT k αs (fresh_of h ?_)
    intro x hx
    refine Finset.mem_union_left _ ?_
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨γ, hγ, by simpa [LftVar.freeLifetimes] using hx⟩
  case cons =>
    intro T n τs υs ih ihυ k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih k αs ρs (fresh_list_full h Finset.subset_union_left),
      ihυ k αs ρs (fresh_list_full h Finset.subset_union_right)]
  case fnPtr =>
    intro n C τs τ ihs ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    have hA : (αs.map (·.map (LftVar.shift k))).map (·.map (LftVar.shift 0)) =
        (αs.map (·.map (LftVar.shift 0))).map (·.map (LftVar.shift (k + 1))) := by
      simp only [List.map_map, Function.comp_def, Option.map_map,
        LftVar.shift_shift (Nat.zero_le k)]
    have hR : (ρs.map (Ty.shiftLft k)).map (Ty.shiftLft 0) =
        (ρs.map (Ty.shiftLft 0)).map (Ty.shiftLft (k + 1)) := by
      simp only [List.map_map, Function.comp_def,
        fun τ => Ty.shiftLft_shiftLft τ 0 k (Nat.zero_le k)]
    simp only [Ty.substDecl, Ty.open, TypeDecl.extendArgs_map_shift, hA, hR]
    rw [TypeDecl.substConstraints_openLft_extend hT (k + 1) _
        (fresh_of h (by intro x hx; simp [hx])),
      ihs (k + 1) _ _ (fresh_list_full h (by intro x hx; simp [hx])),
      ih (k + 1) _ _ (fresh_of h (by intro x hx; simp [hx]))]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih₀ k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ih₁ k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case variants =>
    intro T τs V ih ihV k αs ρs h
    rw [Ty.substDecl_variants, Ty.open_variants, Ty.open_variants, Ty.substDecl_variants,
      ih k αs ρs (fun β hβ τ hτ hm => h β hβ
        (Ty.mem_fullLifetimes_variants.mpr (Or.inl (Tys.mem_foldl_fullLifetimes hτ hm)))),
      Variants.map_optMap_comm fun υs hυs => ihV υs hυs k αs ρs (fun β hβ υ hυ hm => h β hβ
        (Ty.mem_fullLifetimes_variants.mpr (Or.inr ⟨υs, hυs, υ, hυ, hm⟩)))]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k αs ρs h
    simp only [List.map_cons]
    rw [ih k αs ρs (fun β hβ => h β hβ τ List.mem_cons_self),
      ihs k αs ρs (fun β hβ υ hυ => h β hβ υ (List.mem_cons_of_mem _ hυ))]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- With arguments that never instantiate a binder with a bound lifetime,
    shifting the arguments does not change the instantiation of a lifetime. -/
theorem TypeDecl.substLftVar_map_shift {T_d : TypeDecl} {αs : List (Option LftVar)}
    (hb : ∀ γ b, T_d.lftArg αs γ ≠ some (.bound b)) (k : Nat) (α : Option LftVar) :
    T_d.substLftVar (αs.map (·.map (LftVar.shift k))) α = T_d.substLftVar αs α := by
  rcases α with _ | ⟨γ⟩ | b
  · rfl
  · simp only [TypeDecl.substLftVar,
      ← TypeDecl.lftArg_map (f := (·.map (LftVar.shift k))) rfl]
    cases h : T_d.lftArg αs γ with
    | none => rfl
    | some x =>
        rcases x with y | b
        · rfl
        · exact absurd h (hb γ b)
  · rfl

/-- Off the fresh lifetimes, the extended instantiation is the original one. -/
theorem TypeDecl.substLftVar_extend_agree {T_d : TypeDecl} {αs : List (Option LftVar)}
    {βs : List Lifetime} {α : Option LftVar} (hα : ∀ β ∈ βs, α ≠ some (.free β)) :
    (T_d.extendLfts βs).substLftVar (T_d.extendArgs αs βs) α = T_d.substLftVar αs α := by
  rcases α with _ | ⟨γ⟩ | b
  · rfl
  · simp only [TypeDecl.substLftVar]
    by_cases hb : γ ∈ T_d.boundLifetimes
    · exact TypeDecl.lftArg_extend_of_bound hb
    · rw [TypeDecl.lftArg_extend_none hb (fun h => hα γ h rfl)]
      simp only [TypeDecl.lftArg, TypeDecl.findIdx?_eq_none_of_not_bound hb]
  · rfl

/-- The extended instantiation never yields a bound lifetime. -/
theorem TypeDecl.lftArg_extend_ne_bound {T_d : TypeDecl} {αs : List (Option LftVar)}
    {βs : List Lifetime}
    (hb : ∀ γ b, T_d.lftArg αs γ ≠ some (.bound b)) (γ : Lifetime) (b : BoundLft) :
    (T_d.extendLfts βs).lftArg (T_d.extendArgs αs βs) γ ≠ some (.bound b) := by
  by_cases hγ : γ ∈ T_d.boundLifetimes
  · rw [TypeDecl.lftArg_extend_of_bound hγ]
    exact hb γ b
  · by_cases hβ : γ ∈ βs
    · rw [TypeDecl.lftArg_extend_of_fresh hγ hβ]
      simp
    · rw [TypeDecl.lftArg_extend_none hγ hβ]
      simp

open Classical in
/-- **Opening binders on both sides of a lifetime map, at different fresh
    lifetimes.** A map `s₀` sending the orderings and dead lifetimes of `Γ_d` to
    those of `Γ`, whose images avoid the fresh `β⃗'`, extends to a map `s` that
    sends the orderings and dead lifetimes of `Γ_d ∪ {β⃗, C}` to those of
    `Γ ∪ {β⃗', s(C)}`. -/
theorem LftCtx.extend_map₂ {Γ_d Γ : LftCtx} {βs βs' : List Lifetime} {C : List LftOptConstraint}
    (s s₀ : Option Lifetime → Option Lifetime)
    (hle : ∀ {a b}, LftLe Γ_d a b → LftLe Γ (s₀ a) (s₀ b))
    (hdead : ∀ {a}, LftDead Γ_d a → LftDead Γ (s₀ a))
    (himg : ∀ a, ∀ β ∈ βs', s₀ a ≠ some β)
    (hagree : ∀ a, (∀ β ∈ βs, a ≠ some β) → s a = s₀ a)
    (hfree : ∀ x, s (some x) = none ∨ ∃ y, s (some x) = some y)
    (hβd : ∀ β ∈ βs, β ∉ Γ_d.live) :
    (∀ {a b}, LftLe (Γ_d.extend βs C) a b →
      LftLe (Γ.extend βs' (C.map (fun c => ⟨s c.shorter, s c.longer⟩))) (s a) (s b)) ∧
    (∀ {a}, LftDead (Γ_d.extend βs C) a →
      LftDead (Γ.extend βs' (C.map (fun c => ⟨s c.shorter, s c.longer⟩))) (s a)) := by
  set C' : List LftOptConstraint := C.map (fun c => ⟨s c.shorter, s c.longer⟩) with hC'
  have hE := LftCtx.extend_eq_killSet Γ βs' C'
  have hEd := LftCtx.extend_eq_killSet Γ_d βs C
  have hdR : ∀ {a}, LftDead Γ a → (∀ β ∈ βs', a ≠ some β) →
      LftDead (Γ.extendPre βs' C') a := by
    intro a hd hne
    cases hd with
    | @dead y hdeq hy =>
        subst hdeq
        exact .dead rfl (fun h => (LftCtx.mem_extendPre_live.mp h).elim hy
          (fun hb => hne y hb rfl))
    | emptyDead hdeq =>
        subst hdeq
        exact (.emptyDead rfl)
  have hQd : ∀ {a}, LftDead (Γ_d.extendPre βs C) a →
      LftDead Γ_d a ∧ ∀ β ∈ βs, a ≠ some β := by
    intro a hd
    cases hd with
    | @dead y hdeq hy =>
        subst hdeq
        refine ⟨.dead rfl (fun h => hy (LftCtx.mem_extendPre_live.mpr (Or.inl h))), ?_⟩
        rintro β hβ heq
        cases heq
        exact hy (LftCtx.mem_extendPre_live.mpr (Or.inr hβ))
    | emptyDead hdeq =>
        subst hdeq
        exact ⟨(.emptyDead rfl), fun _ _ h => by cases h⟩
  /- a lifetime dead on the source side (and not fresh) maps to a dead one -/
  have hdS : ∀ {a}, LftDead (Γ_d.extendPre βs C) a → LftDead (Γ.extendPre βs' C') (s a) := by
    intro a hd
    obtain ⟨hd', hne⟩ := hQd hd
    rw [hagree a hne]
    exact hdR (hdead hd') (himg a)
  have hii : ∀ {a}, LftDead (Γ_d.extendPre βs C) a → LftDead (Γ.extend βs' C') (s a) := by
    intro a hd
    rw [hE]
    exact LftDead.killSet_mono _ (hdS hd)
  have hcm : ∀ {c}, c ∈ C → (⟨s c.shorter, s c.longer⟩ : LftOptConstraint) ∈ C' :=
    fun hc => List.mem_map.mpr ⟨_, hc, rfl⟩
  /- the source of a constraint whose target is dead is killed on the target side -/
  have hkill : ∀ {c}, c ∈ C → ∀ {u}, c.shorter = some u →
      LftDead (Γ.extendPre βs' C') (s c.longer) →
      LftDead (Γ.extend βs' C') (s (some u)) := by
    intro c hc u hcs hcl
    rcases hfree u with hu | ⟨y, hy⟩
    · rw [hu]; exact (.emptyDead rfl)
    · rw [hy, hE]
      by_cases hyl : y ∈ (Γ.extendPre βs' C').live
      · exact LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr
          ⟨hyl, _, hcm hc, by rw [hcs, hy], hcl⟩)
      · exact LftDead.killSet_mono _ (.dead rfl hyl)
  have hiii : ∀ k ∈ Γ_d.extendKilled βs C, LftDead (Γ.extend βs' C') (s (some k)) := by
    intro k hk
    obtain ⟨_, c, hcC, hcs, hcl⟩ := LftCtx.mem_extendKilled.mp hk
    exact hkill hcC hcs (hdS hcl)
  have hi : ∀ u v, (⟨u, v⟩ : LftConstraint) ∈ (Γ_d.extendPre βs C).constraints →
      LftLe (Γ.extend βs' C') (s (some u)) (s (some v)) := by
    intro u v huv
    rcases LftCtx.mem_extendPre_constraints huv with hΓ | ⟨⟨c, hcC, hcs, hcl⟩, _, _⟩
    · have hul := (Γ_d.liveValid _ hΓ).1
      have hvl := (Γ_d.liveValid _ hΓ).2
      have hnu : ∀ β ∈ βs, (some u : Option Lifetime) ≠ some β := by
        rintro β hβ heq; cases heq; exact hβd _ hβ hul
      have hnv : ∀ β ∈ βs, (some v : Option Lifetime) ≠ some β := by
        rintro β hβ heq; cases heq; exact hβd _ hβ hvl
      rw [hagree _ hnu, hagree _ hnv]
      have hsub : Γ.constraints ⊆ (Γ.extendPre βs' C').constraints :=
        fun _ h => Finset.mem_union_left _ h
      rcases LftLe.dead_or_of_constraints_subset hsub (hle (.assum hΓ)) with hdu | hle'
      · refine .deadLe ?_
        rw [hE]
        exact LftDead.killSet_mono _ (hdR hdu (himg _))
      · rw [hE]
        exact hle'.killSet_mono _
    · rcases hfree u with hu | ⟨y, hy⟩
      · rw [hu]; exact .deadLe (.emptyDead rfl)
      · by_cases hyl : y ∈ (Γ.extendPre βs' C').live
        · rcases hfree v with hv | ⟨y', hy'⟩
          · refine .deadLe (hkill hcC hcs ?_)
            rw [hcl, hv]; exact (.emptyDead rfl)
          · by_cases hyl' : y' ∈ (Γ.extendPre βs' C').live
            · rw [hy, hy', hE]
              exact (LftLe.assum (LftCtx.mem_extendPre_constraints_of (hcm hcC)
                (by rw [hcs, hy]) (by rw [hcl, hy']) hyl hyl')).killSet_mono _
            · refine .deadLe (hkill hcC hcs ?_)
              rw [hcl, hy']; exact .dead rfl hyl'
        · rw [hy, hE]
          exact .deadLe (LftDead.killSet_mono _ (.dead rfl hyl))
  have hlift : ∀ {a b}, LftLe (Γ_d.extendPre βs C) a b →
      LftLe (Γ.extend βs' C') (s a) (s b) := by
    intro a b h
    induction h with
    | refl heq => exact .reflOld (congrArg s heq)
    | assum hc => exact hi _ _ hc
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hii hd)
  have hD : ∀ {a}, LftDead (Γ_d.extend βs C) a → LftDead (Γ.extend βs' C') (s a) := by
    intro a hd
    rw [hEd] at hd
    cases hd with
    | @dead x hdeq hx =>
        subst hdeq
        by_cases hxP : x ∈ (Γ_d.extendPre βs C).live
        · have hk : ∃ k ∈ Γ_d.extendKilled βs C,
              LftLe (Γ_d.extendPre βs C) (some x) (some k) :=
            Classical.byContradiction fun hn => hx (Finset.mem_filter.mpr ⟨hxP, hn⟩)
          obtain ⟨k, hkK, hle'⟩ := hk
          exact LftDead.leDead (hiii k hkK) (hlift hle')
        · exact hii (.dead rfl hxP)
    | emptyDead hdeq =>
        subst hdeq
        exact hii (.emptyDead rfl)
  refine ⟨fun {a b} h => ?_, hD⟩
  induction h with
  | refl heq => exact .reflOld (congrArg s heq)
  | assum hc => exact hlift (.assum (Finset.mem_filter.mp (hEd ▸ hc)).1)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hD hd)


open Classical in
/-- **Opening a binder on both sides of a lifetime map.** A map `s₀` sending
    the orderings and dead lifetimes of `Γ_d` to those of `Γ`, whose images avoid
    the fresh `β⃗`, extends to a map `s` fixing `β⃗` that sends the orderings and
    dead lifetimes of `Γ_d ∪ {β⃗, C}` to those of `Γ ∪ {β⃗, s(C)}`. -/
theorem LftCtx.extend_map {Γ_d Γ : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    (s s₀ : Option Lifetime → Option Lifetime)
    (hle : ∀ {a b}, LftLe Γ_d a b → LftLe Γ (s₀ a) (s₀ b))
    (hdead : ∀ {a}, LftDead Γ_d a → LftDead Γ (s₀ a))
    (himg : ∀ a, ∀ β ∈ βs, s₀ a ≠ some β)
    (hagree : ∀ a, (∀ β ∈ βs, a ≠ some β) → s a = s₀ a)
    (hfree : ∀ x, s (some x) = none ∨ ∃ y, s (some x) = some y)
    (hβd : ∀ β ∈ βs, β ∉ Γ_d.live) :
    (∀ {a b}, LftLe (Γ_d.extend βs C) a b →
      LftLe (Γ.extend βs (C.map (fun c => ⟨s c.shorter, s c.longer⟩))) (s a) (s b)) ∧
    (∀ {a}, LftDead (Γ_d.extend βs C) a →
      LftDead (Γ.extend βs (C.map (fun c => ⟨s c.shorter, s c.longer⟩))) (s a)) :=
  LftCtx.extend_map₂ s s₀ hle hdead himg hagree hfree hβd

/-- A lifetime whose free lifetimes are all instantiated by themselves is
    unchanged by the instantiation. -/
theorem TypeDecl.substLftVar_eq_self {T_d : TypeDecl} {αs : List (Option LftVar)}
    {α : Option LftVar} (h : ∀ x ∈ LftVar.freeLifetimes α, T_d.lftArg αs x = some (.free x)) :
    T_d.substLftVar αs α = α := by
  rcases α with _ | ⟨x⟩ | b
  · rfl
  · exact h x (by simp [LftVar.freeLifetimes, LftVar.toFree?])
  · rfl

/-- **Instantiating at the identity.** A declaration without type arguments,
    whose lifetime arguments instantiate every free lifetime of `τ` by itself
    (and are not shifted under binders), leaves `τ` unchanged. -/
theorem Ty.substDecl_eq_self {T_d : TypeDecl} {αs : List (Option LftVar)}
    (hαs : αs.map (·.map (LftVar.shift 0)) = αs) (hty : ∀ a, T_d.tyArg [] a = none) :
    ∀ τ : Ty, (∀ x ∈ τ.fullLifetimes, T_d.lftArg αs x = some (.free x)) →
      τ.substDecl T_d αs [] = τ := by
  have hl : ∀ {τs : List Ty} {τ : Ty} {x : Lifetime}, τ ∈ τs → x ∈ τ.fullLifetimes →
      x ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ :=
    fun hτ hx => Tys.mem_foldl_fullLifetimes hτ hx
  intro τ
  induction τ using Ty.induct with
  | lit | symbolic => intro; simp only [Ty.substDecl]
  | var a => intro; simp only [Ty.substDecl, hty, Option.getD_none]
  | tuple τs ih =>
      intro h
      simp only [Ty.substDecl]
      refine congrArg _ ((List.map_congr_left (fun τ hτ => ?_)).trans (List.map_id' _))
      exact ih τ hτ (fun x hx => h x (by simpa only [Ty.fullLifetimes] using hl hτ hx))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl, ihp (fun x hx => h x (Or.inl (Or.inr hx))),
        ihc (fun x hx => h x (Or.inr hx)),
        TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl (Or.inl hx)))]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl, ih (fun x hx => h x (Or.inr hx)),
        TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl hx))]
  | box τ ih | bot τ ih =>
      intro h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.substDecl, ih h]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl, ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))), ihf (fun x hx => h x (Or.inr hx)),
        TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl (Or.inr hx)))]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl, ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        ihf (fun x hx => h x (Or.inr hx)),
        TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl (Or.inr hx)))]
  | adt T βs τs ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl]
      congr 1
      · refine (List.map_congr_left (fun β hβ => TypeDecl.substLftVar_eq_self
          (fun x hx => h x (Or.inl ?_)))).trans (List.map_id' _)
        rcases β with _ | ⟨y⟩ | b
        · simp [LftVar.freeLifetimes, LftVar.toFree?] at hx
        · simp only [LftVar.freeLifetimes, LftVar.toFree?, Option.toList_some,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_singleton] at hx
          subst hx
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨_, hβ, by simp [LftVar.toFree?]⟩
        · simp [LftVar.freeLifetimes, LftVar.toFree?] at hx
      · refine (List.map_congr_left (fun τ hτ => ?_)).trans (List.map_id' _)
        exact ih τ hτ (fun x hx => h x (Or.inr (hl hτ hx)))
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl]
      congr 1
      · refine (List.map_congr_left (fun τ hτ => ?_)).trans (List.map_id' _)
        exact ihτ τ hτ (fun x hx => h x (Or.inl (hl hτ hx)))
      · refine (List.map_congr_left (fun τ hτ => ?_)).trans (List.map_id' _)
        exact ihυ τ hτ (fun x hx => h x (Or.inr (hl hτ hx)))
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl, hαs, List.map_nil, ih (fun x hx => h x (Or.inr hx))]
      congr 1
      · refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id' _)
        rw [TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl (Or.inl
            (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hx⟩)))),
          TypeDecl.substLftVar_eq_self (fun x hx => h x (Or.inl (Or.inl
            (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hx⟩))))]
      · refine (List.map_congr_left (fun τ hτ => ?_)).trans (List.map_id' _)
        exact ihs τ hτ (fun x hx => h x (Or.inl (Or.inr (hl hτ hx))))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substDecl, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]
  | variants T τs V ihτ ihV =>
      intro h
      rw [Ty.substDecl_variants,
        (List.map_congr_left (fun τ hτ => ihτ τ hτ (fun x hx => h x
          (Ty.mem_fullLifetimes_variants.mpr (Or.inl (hl hτ hx)))))).trans (List.map_id' _),
        Variants.map_optMap_id fun υs hυs => (List.map_congr_left (fun υ hυ => ihV υs hυs υ hυ
          (fun x hx => h x (Ty.mem_fullLifetimes_variants.mpr (Or.inr ⟨υs, hυs, υ, hυ,
              hx⟩))))).trans
          (List.map_id' _)]

end BorrowCheck.BC

end
