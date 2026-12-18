module

public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.Basic

/-!
# Instantiating a declaration under a function-pointer binder, with renaming

A variant of `HR/DeclExtend.lean` for the function-pointer cases of the
substitution lemmas (`Substitution.lean`), whose induction hypotheses are at the
*fixed* lifetimes `β⃗` opening the source binder, while the target binder is
opened at lifetimes `γ⃗` fresh for the target. The lifetimes `β⃗` become extra
binders of the declaration, instantiated by `γ⃗`; they are *prepended*, so that
they shadow binders of the declaration with the same names (a binder of the
declaration may coincide with some `β`, when it is dead in the source context).

Also: a simulation of lifetime contexts extends along fresh extensions
(`LftCtx.extend_simulation`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The declaration `T_d` with the extra lifetime binders `βs` in front. -/
def TypeDecl.prependLfts (T_d : TypeDecl) (βs : List Lifetime) : TypeDecl :=
  { T_d with lifetimes := βs.map (fun β => (⟨β, .invariant⟩ : LftBinder)) ++ T_d.lifetimes }

theorem TypeDecl.prependLfts_tyArg {T_d : TypeDecl} {βs : List Lifetime}
    {τs : List Ty} {a : String} :
    (T_d.prependLfts βs).tyArg τs a = T_d.tyArg τs a := rfl

theorem TypeDecl.lftArg_prepend_of_not_mem {L : Type} {T_d : TypeDecl} {βs : List Lifetime}
    {pre αs : List (Option L)} (hlen : pre.length = βs.length) {x : Lifetime} (hx : x ∉ βs) :
    (T_d.prependLfts βs).lftArg (pre ++ αs) x = T_d.lftArg αs x := by
  have hn : (βs.map (fun β => (⟨β, .invariant⟩ : LftBinder))).findIdx?
      (fun b => b.name = x) = none := by
    simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not, List.mem_map]
    rintro _ ⟨β, hβ, rfl⟩ rfl
    exact hx hβ
  cases h : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none =>
      simp only [TypeDecl.lftArg, TypeDecl.prependLfts, List.findIdx?_append, hn, h,
        Option.none_or, Option.map_none]
  | some j =>
      simp only [TypeDecl.lftArg, TypeDecl.prependLfts, List.findIdx?_append, hn, h,
        Option.none_or, Option.map_some, List.length_map]
      rw [List.getElem?_append_right (by omega)]
      congr 2
      omega

theorem TypeDecl.lftArg_prepend_getElem {L : Type} {T_d : TypeDecl} {βs : List Lifetime}
    (hnd : βs.Nodup) {pre αs : List (Option L)} (hlen : pre.length = βs.length) {i : Nat}
    (hi : i < βs.length) :
    (T_d.prependLfts βs).lftArg (pre ++ αs) βs[i] = (pre[i]?).getD none := by
  have hf : (βs.map (fun β => (⟨β, .invariant⟩ : LftBinder)) ++ T_d.lifetimes).findIdx?
      (fun b => b.name = βs[i]) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp; omega, ?_, ?_⟩
    · simp [List.getElem_append_left (show i < (βs.map _).length by simpa using hi)]
    · intro j hj
      have hj' : j < βs.length := by omega
      simp only [List.getElem_append_left (show j < (βs.map
        (fun β => (⟨β, .invariant⟩ : LftBinder))).length by simpa using hj'),
        List.getElem_map, decide_eq_true_eq]
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
  simp only [TypeDecl.lftArg, TypeDecl.prependLfts, hf]
  rw [List.getElem?_append_left (by omega)]

/-- The prepended arguments are free, hence unchanged by shifting. -/
@[simp] theorem TypeDecl.prependArgs_map_shift (γs : List Lifetime)
    (αs : List (Option LftVar)) (c : Nat) :
    (γs.map (fun γ => some (LftVar.free γ)) ++ αs).map (·.map (LftVar.shift c)) =
      γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift c)) := by
  simp only [List.map_append, List.map_map, Function.comp_def, Option.map_some]
  rfl

/-- **Instantiation commutes with opening, with renaming**, atom case. -/
theorem TypeDecl.substLftVar_openLft_prepend {T_d : TypeDecl} {βs γs : List Lifetime}
    (hnd : βs.Nodup) (hlen : γs.length = βs.length) (k : Nat) (αs : List (Option LftVar))
    {α : Option LftVar} (hα : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes α) :
    (T_d.substLftVar (αs.map (·.map (LftVar.shift k))) α).bind
        (LftVar.open (γs.map some) k) =
      (T_d.prependLfts βs).substLftVar
        (γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift k)))
        (α.bind (LftVar.open (βs.map some) k)) := by
  have hlen' : (γs.map (fun γ => some (LftVar.free γ))).length = βs.length := by simpa using hlen
  rcases α with _ | ⟨x⟩ | ⟨d, i⟩
  · rfl
  · have hx : x ∉ βs := fun h => hα x h (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp only [TypeDecl.substLftVar, Option.bind_some, LftVar.open]
    rw [TypeDecl.lftArg_prepend_of_not_mem hlen' hx,
      ← TypeDecl.lftArg_map (f := (·.map (LftVar.shift k))) rfl,
      LftVar.bind_openLft_map_shift]
  · simp only [TypeDecl.substLftVar, Option.bind_some, LftVar.open]
    by_cases hd : d = k
    · simp only [hd, ite_true, List.getElem?_map]
      by_cases hi : i < βs.length
      · have hiγ : i < γs.length := by omega
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiγ]
        simp only [Option.map_some, LftVar.ofOpt]
        rw [TypeDecl.lftArg_prepend_getElem hnd hlen' hi]
        simp [List.getElem?_map, List.getElem?_eq_getElem hiγ]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        simp only [Option.map_none]
    · simp only [hd, ite_false]

/-- **Instantiation commutes with opening, with renaming**, constraints. -/
theorem TypeDecl.substConstraints_openLft_prepend {T_d : TypeDecl} {βs γs : List Lifetime}
    (hnd : βs.Nodup) (hlen : γs.length = βs.length) (k : Nat) (αs : List (Option LftVar))
    {C : List LftVarConstraint} (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.open (γs.map some) k
        (T_d.substConstraints (αs.map (·.map (LftVar.shift k))) C) =
      (T_d.prependLfts βs).substConstraints
        (γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift k)))
        (LftVarConstraint.open (βs.map some) k C) := by
  simp only [LftVarConstraint.open, TypeDecl.substConstraints, List.map_map,
    Function.comp_def]
  refine List.map_congr_left (fun c hc => ?_)
  have hs : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes c.shorter := fun β hβ hm =>
    hC β hβ (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩)
  have hl : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes c.longer := fun β hβ hm =>
    hC β hβ (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩)
  rw [TypeDecl.substLftVar_openLft_prepend hnd hlen k αs hs,
    TypeDecl.substLftVar_openLft_prepend hnd hlen k αs hl]

private theorem fresh_of {βs : List Lifetime} {X Y : Finset Lifetime}
    (h : ∀ β ∈ βs, β ∉ X) (hs : Y ⊆ X) : ∀ β ∈ βs, β ∉ Y :=
  fun β hβ hm => h β hβ (hs hm)

private theorem fresh_list {βs : List Lifetime} {X : Finset Lifetime} {τs : List Ty}
    (h : ∀ β ∈ βs, β ∉ X) (hs : τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ⊆ X) :
    ∀ β ∈ βs, ∀ τ ∈ τs, β ∉ τ.fullLifetimes :=
  fun β hβ _ hτ hm => h β hβ (hs (Tys.mem_foldl_fullLifetimes hτ hm))

/-- **Instantiation commutes with opening, with renaming.** Instantiating `T_d`
    and then opening the binder `k` at `γ⃗` is opening it at `β⃗` (fresh for the
    type) and then instantiating `T_d` with the extra binders `β⃗` in front,
    instantiated by `γ⃗`. -/
theorem Ty.substDecl_openLft_prepend {T_d : TypeDecl} {βs γs : List Lifetime}
    (hnd : βs.Nodup) (hlen : γs.length = βs.length) (τ : Ty) :
    ∀ (k : Nat) (αs : List (Option LftVar)) (ρs : List Ty),
      (∀ β ∈ βs, β ∉ τ.fullLifetimes) →
      (τ.substDecl T_d (αs.map (·.map (LftVar.shift k))) (ρs.map (Ty.shiftLft k))).open
          (γs.map some) k =
        (τ.open (βs.map some) k).substDecl (T_d.prependLfts βs)
          (γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift k))) (ρs.map (Ty.shiftLft k)) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (k : Nat) (αs : List (Option LftVar)) (ρs : List Ty),
      (∀ β ∈ βs, β ∉ τ.fullLifetimes) →
      (τ.substDecl T_d (αs.map (·.map (LftVar.shift k))) (ρs.map (Ty.shiftLft k))).open
          (γs.map some) k =
        (τ.open (βs.map some) k).substDecl (T_d.prependLfts βs)
          (γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift k))) (ρs.map (Ty.shiftLft k)))
    (motive_2 := fun τs => ∀ (k : Nat) (αs : List (Option LftVar)) (ρs : List Ty),
      (∀ β ∈ βs, ∀ τ ∈ τs, β ∉ τ.fullLifetimes) →
      (τs.map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift k)))
          (ρs.map (Ty.shiftLft k)))).map (Ty.open (γs.map some) k) =
        (τs.map (Ty.open (βs.map some) k)).map (Ty.substDecl (T_d.prependLfts βs)
          (γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift k))) (ρs.map (Ty.shiftLft k))))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (k : Nat) (αs : List (Option LftVar))
                            (ρs : List Ty),
      (∀ β ∈ βs, ∀ τ ∈ υs, β ∉ τ.fullLifetimes) →
      (υs.map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift k)))
          (ρs.map (Ty.shiftLft k)))).map (Ty.open (γs.map some) k) =
        (υs.map (Ty.open (βs.map some) k)).map (Ty.substDecl (T_d.prependLfts βs)
          (γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift k))) (ρs.map
              (Ty.shiftLft k))))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (k : Nat) (αs : List (Option LftVar))
                              (ρs : List Ty),
      (∀ β ∈ βs, ∀ τ ∈ υs, β ∉ τ.fullLifetimes) →
      (υs.map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift k)))
          (ρs.map (Ty.shiftLft k)))).map (Ty.open (γs.map some) k) =
        (υs.map (Ty.open (βs.map some) k)).map (Ty.substDecl (T_d.prependLfts βs)
          (γs.map (fun γ => some (LftVar.free γ)) ++ αs.map (·.map (LftVar.shift k))) (ρs.map
              (Ty.shiftLft k))))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.open]
  case var =>
    intro a k αs ρs _
    simp only [Ty.substDecl, Ty.open, TypeDecl.prependLfts_tyArg,
      TypeDecl.tyArg_map_ext]
    cases T_d.tyArg ρs a with
    | none => simp only [Option.map_none, Option.getD_none, Ty.open]
    | some ρ => simp only [Option.map_some, Option.getD_some, Ty.openLft_shiftLft]
  case tuple =>
    intro τs ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih k αs ρs (fresh_list h subset_rfl)]
  case mutBorrow =>
    intro α p q ihp ihq k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [TypeDecl.substLftVar_openLft_prepend hnd hlen k αs (fresh_of h (by intro x hx; simp [hx])),
      ihp k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihq k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i α p ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [TypeDecl.substLftVar_openLft_prepend hnd hlen k αs (fresh_of h (by intro x hx; simp [hx])),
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
    rw [TypeDecl.substLftVar_openLft_prepend hnd hlen k αs (fresh_of h (by intro x hx; simp [hx])),
      TypeDecl.substLftVar_openLft_prepend hnd hlen k αs (α := β)
        (fresh_of h (by intro x hx; simp [hx])),
      ihp k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihf k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case resLoan =>
    intro α p q β f ihp ihq ihf k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [TypeDecl.substLftVar_openLft_prepend hnd hlen k αs (fresh_of h (by intro x hx; simp [hx])),
      TypeDecl.substLftVar_openLft_prepend hnd hlen k αs (α := β)
        (fresh_of h (by intro x hx; simp [hx])),
      ihp k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihq k αs ρs (fresh_of h (by intro x hx; simp [hx])),
      ihf k αs ρs (fresh_of h (by intro x hx; simp [hx]))]
  case adt =>
    intro T γs τs ih k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih k αs ρs (fresh_list h Finset.subset_union_right)]
    congr 1
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left (fun γ hγ => ?_)
    refine TypeDecl.substLftVar_openLft_prepend hnd hlen k αs (fresh_of h ?_)
    intro x hx
    refine Finset.mem_union_left _ ?_
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨γ, hγ, by simpa [LftVar.freeLifetimes] using hx⟩
  case cons =>
    intro T n τs υs ih ihυ k αs ρs h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.substDecl, Ty.open]
    rw [ih k αs ρs (fresh_list h Finset.subset_union_left),
      ihυ k αs ρs (fresh_list h Finset.subset_union_right)]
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
    simp only [Ty.substDecl, Ty.open, TypeDecl.prependArgs_map_shift, hA, hR]
    rw [TypeDecl.substConstraints_openLft_prepend hnd hlen (k + 1) _
        (fresh_of h (by intro x hx; simp [hx])),
      ihs (k + 1) _ _ (fresh_list h (by intro x hx; simp [hx])),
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


/-- The image of a constraint under a map of lifetimes. -/
def LftOptConstraint.bindMap (f : Lifetime → Option Lifetime) (c : LftOptConstraint) :
    LftOptConstraint :=
  ⟨c.shorter.bind f, c.longer.bind f⟩

open Classical in
/-- **A simulation of lifetime contexts extends along fresh extensions.** If `f`
    maps the orderings and the deadness of `Γ_d` to those of `Γ`, the lifetimes `β⃗`
    are fresh for `Γ_d` and `f` sends every other lifetime outside `γ⃗`, then `f`
    maps the orderings and deadness of `Γ_d ∪ {β⃗, C}` to those of
    `Γ ∪ {γ⃗, f(C)}`. -/
theorem LftCtx.extend_simulation {Γ_d Γ : LftCtx} {f : Lifetime → Option Lifetime}
    (hle : ∀ {a b : Option Lifetime}, LftLe Γ_d a b → LftLe Γ (a.bind f) (b.bind f))
    (hdead : ∀ {a : Option Lifetime}, LftDead Γ_d a → LftDead Γ (a.bind f))
    {βs γs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ_d.live)
    (hf : ∀ x, x ∉ βs → LftAvoids γs.toFinset (f x))
    (C : List LftOptConstraint) :
    (∀ {a b : Option Lifetime}, LftLe (Γ_d.extend βs C) a b →
      LftLe (Γ.extend γs (C.map (LftOptConstraint.bindMap f))) (a.bind f) (b.bind f)) ∧
    (∀ {a : Option Lifetime}, LftDead (Γ_d.extend βs C) a →
      LftDead (Γ.extend γs (C.map (LftOptConstraint.bindMap f))) (a.bind f)) := by
  have hLE := Ctx.LeExcept.extend_self Γ (βs := γs) (C.map (LftOptConstraint.bindMap f))
  have hsat : ∀ c ∈ C, LftLe (Γ.extend γs (C.map (LftOptConstraint.bindMap f)))
      (c.shorter.bind f) (c.longer.bind f) := fun c hc =>
    LftCtx.extend_satisfies_of_mem Γ γs (List.mem_map_of_mem (f := LftOptConstraint.bindMap f) hc)
  have hdeadPre : ∀ x, x ∉ (Γ_d.extendPre βs C).live →
      LftDead (Γ.extend γs (C.map (LftOptConstraint.bindMap f))) (f x) := by
    intro x hx
    rw [LftCtx.mem_extendPre_live] at hx
    have hx₁ : x ∉ Γ_d.live := fun h => hx (Or.inl h)
    have hx₂ : x ∉ βs := fun h => hx (Or.inr h)
    exact hLE.lftDead (hdead (a := some x) (.dead rfl hx₁)) (hf x hx₂)
  have hdeadPre' : ∀ {a : Option Lifetime}, LftDead (Γ_d.extendPre βs C) a →
      LftDead (Γ.extend γs (C.map (LftOptConstraint.bindMap f))) (a.bind f) := by
    intro a hd
    cases hd with
    | dead hdeq hx =>
        cases hdeq
        exact hdeadPre _ hx
    | emptyDead hdeq =>
        cases hdeq
        exact (.emptyDead rfl)
  have hpre : ∀ {a b : Option Lifetime}, LftLe (Γ_d.extendPre βs C) a b →
      LftLe (Γ.extend γs (C.map (LftOptConstraint.bindMap f))) (a.bind f) (b.bind f) := by
    intro a b h
    induction h with
    | refl heq => exact .reflOld (congrArg (·.bind f) heq)
    | @assum u v hm =>
        rcases LftCtx.mem_extendPre_constraints hm with h | ⟨⟨c, hc, hs, hl⟩, -⟩
        · have hu : u ∉ βs := fun hu => hβ u hu (Γ_d.liveValid _ h).1
          exact hLE.lftLe (hle (.assum h)) (hf u hu)
        · have := hsat c hc
          rw [hs, hl] at this
          exact this
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hdeadPre' hd)
  have hdead' : ∀ {a : Option Lifetime}, LftDead (Γ_d.extend βs C) a →
      LftDead (Γ.extend γs (C.map (LftOptConstraint.bindMap f))) (a.bind f) := by
    intro a hd
    rw [LftCtx.extend_eq_killSet] at hd
    cases hd with
    | emptyDead hdeq =>
        subst hdeq
        exact (.emptyDead rfl)
    | @dead x hdeq hx =>
        subst hdeq
        by_cases hxp : x ∈ (Γ_d.extendPre βs C).live
        · have hex : ∃ k ∈ Γ_d.extendKilled βs C,
              LftLe (Γ_d.extendPre βs C) (some x) (some k) := by
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨hxp, hne⟩)
          obtain ⟨k, hk, hxk⟩ := hex
          obtain ⟨-, c, hc, hcs, hcd⟩ := LftCtx.mem_extendKilled.mp hk
          have h2 := hsat c hc
          rw [hcs] at h2
          exact LftDead.leDead (hdeadPre' hcd) (.trans (hpre hxk) h2)
        · exact hdeadPre x hxp
  refine ⟨?_, hdead'⟩
  intro a b h
  rw [LftCtx.extend_eq_killSet] at h
  induction h with
  | refl heq => exact .reflOld (congrArg (·.bind f) heq)
  | assum hm => exact hpre (.assum (Finset.mem_filter.mp hm).1)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead' hd)

end BorrowCheck.BC
