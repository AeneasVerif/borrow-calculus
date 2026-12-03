/-
  Facts about BC conditional simplification `Ty.expandFn`/`Env.expandFn`
  (doc/BC/14-statements.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.BC

/-- Simplification of a guard absent from a type leaves the type unchanged. -/
theorem Ty.expand_eq_self (s : SymbolicId) (b : Bool) (v : Ty) :
    s ∉ v.symbolicIds → v.expandFn s b = v := by
  apply Ty.rec
    (motive_1 := fun v => s ∉ v.symbolicIds → v.expandFn s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ →
        vs.map (Ty.expandFn s b) = vs)
    (motive_3 := fun V => ∀ υs, some υs ∈ V →
      s ∉ υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ →
        υs.map (Ty.expandFn s b) = υs)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs →
      s ∉ υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ →
        υs.map (Ty.expandFn s b) = υs)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Ty.expandFn]
  case tuple =>
    intro vs ih hs
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.expandFn, ih hs]
  case mutBorrow =>
    intro α p c ihp ihc hs
    simp only [Ty.symbolicIds, Finset.mem_union, not_or] at hs
    simp only [Ty.expandFn, ihp hs.1, ihc hs.2]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih hs
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.expandFn, ih hs]
  case resBorrow =>
    intro α p β f ihp ihf hs
    simp only [Ty.symbolicIds, Finset.mem_union, not_or] at hs
    simp only [Ty.expandFn, ihp hs.1, ihf hs.2]
  case resLoan =>
    intro α p c β f ihp ihc ihf hs
    simp only [Ty.symbolicIds, Finset.mem_union, not_or] at hs
    simp only [Ty.expandFn, ihp hs.1.1, ihc hs.1.2, ihf hs.2]
  case adt =>
    intro T αs vs ih hs
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.expandFn, ih hs]
  case cons =>
    intro T n ts vs iht ihv hs
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.expandFn, ihv hs]
  case fnPtr =>
    intro n C τs τ ihs ih hs
    simp only [Ty.symbolicIds, Finset.mem_union, not_or] at hs
    simp only [Ty.expandFn, ihs hs.1, ih hs.2]
  case ifThenElse =>
    intro symbol left right ihl ihr hs
    simp only [Ty.symbolicIds, Finset.mem_union, Finset.mem_singleton, not_or] at hs
    simp only [Ty.expandFn, hs.1.1, ↓reduceIte, ihl hs.1.2, ihr hs.2]
  case variants =>
    intro T τs V _ ihV hs
    rw [Ty.expandFn_variants]
    congr 1
    refine Variants.map_optMap_id fun υs hυs => ihV υs hυs fun h => hs ?_
    obtain ⟨υ, hυ, hsυ⟩ := ((mem_foldl_union _ _ _ s).mp h).resolve_left (Finset.notMem_empty s)
    exact Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, υ, hυ, hsυ⟩
  case nil => intro hs; rfl
  case cons =>
    intro v vs ih iht hs
    simp only [foldl_union_cons, Finset.mem_union, not_or] at hs
    simp only [List.map_cons, ih hs.1, iht hs.2]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

private theorem foldl_symbolicIds_map_subset {vs : List Ty} (f : Ty → Ty)
    (h : ∀ v ∈ vs, (f v).symbolicIds ⊆ v.symbolicIds) :
    (vs.map f).foldl (fun acc (v : Ty) => acc ∪ v.symbolicIds) ∅ ⊆
      vs.foldl (fun acc (v : Ty) => acc ∪ v.symbolicIds) ∅ := by
  intro x hx
  obtain ⟨w, hw, hxw⟩ := ((mem_foldl_union _ _ _ x).mp hx).resolve_left
    (Finset.notMem_empty x)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact (mem_foldl_union _ _ _ x).mpr (Or.inr ⟨v, hv, h v hv hxw⟩)

/-- Simplification introduces no symbol. -/
theorem Ty.symbolicIds_expand_subset (s : SymbolicId) (b : Bool) (v : Ty) :
    (v.expandFn s b).symbolicIds ⊆ v.symbolicIds := by
  apply Ty.rec
    (motive_1 := fun v => (v.expandFn s b).symbolicIds ⊆ v.symbolicIds)
    (motive_2 := fun vs => ∀ v ∈ vs, (v.expandFn s b).symbolicIds ⊆ v.symbolicIds)
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ v ∈ υs,
                            (v.expandFn s b).symbolicIds ⊆ v.symbolicIds)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ v ∈ υs,
                              (v.expandFn s b).symbolicIds ⊆ v.symbolicIds)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Ty.expandFn, Finset.Subset.refl]
  case tuple =>
    intro vs ih
    simp only [Ty.expandFn, Ty.symbolicIds]
    exact foldl_symbolicIds_map_subset _ ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.expandFn, Ty.symbolicIds]
    exact Finset.union_subset_union ihp ihc
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simpa only [Ty.expandFn, Ty.symbolicIds] using ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.expandFn, Ty.symbolicIds]
    exact Finset.union_subset_union ihp ihf
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.expandFn, Ty.symbolicIds]
    exact Finset.union_subset_union (Finset.union_subset_union ihp ihc) ihf
  case adt =>
    intro T αs vs ih
    simp only [Ty.expandFn, Ty.symbolicIds]
    exact foldl_symbolicIds_map_subset _ ih
  case cons =>
    intro T n ts vs iht ihv
    simp only [Ty.expandFn, Ty.symbolicIds]
    exact foldl_symbolicIds_map_subset _ ihv
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Ty.expandFn, Ty.symbolicIds]
    exact Finset.union_subset_union (foldl_symbolicIds_map_subset _ ihs) ih
  case ifThenElse =>
    intro symbol left right ihl ihr
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simp only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true, Ty.symbolicIds]
          exact ihr.trans Finset.subset_union_right
      | true =>
          simp only [Ty.expandFn, ↓reduceIte, Ty.symbolicIds]
          exact ihl.trans (Finset.subset_union_right.trans Finset.subset_union_left)
    · simp only [Ty.expandFn, hs, ↓reduceIte, Ty.symbolicIds]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihl) ihr
  case variants =>
    intro T τs V _ ihV x hx
    rw [Ty.expandFn_variants, Ty.mem_symbolicIds_variants] at hx
    obtain ⟨υs', hυs', υ', hυ', hx⟩ := hx
    obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    exact Ty.mem_symbolicIds_variants.mpr ⟨υs, h₀, υ, hυ, ihV υs h₀ υ hυ hx⟩
  case nil => intro v hv; cases hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

theorem Env.symbolicIds_expand_subset (s : SymbolicId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).symbolicIds ⊆ Ω.symbolicIds := by
  intro x hx
  simp only [Env.expandFn, Env.symbolicIds] at hx ⊢
  obtain ⟨p, hp, hxp⟩ := ((mem_foldl_union _ _ _ x).mp hx).resolve_left
    (Finset.notMem_empty x)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (mem_foldl_union _ _ _ x).mpr
    (Or.inr ⟨q, hq, Ty.symbolicIds_expand_subset s b q.2 hxp⟩)

/-- Simplification commutes with opening a binder. -/
theorem Ty.openLft_expand (gs : SymbolicId) (gb : Bool)
    (βs : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open βs k).expandFn gs gb = (τ.expandFn gs gb).open βs k := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ k,
      (τ.open βs k).expandFn gs gb = (τ.expandFn gs gb).open βs k)
    (motive_2 := fun vs => ∀ k, (vs.map (Ty.open βs k)).map (Ty.expandFn gs gb) =
      (vs.map (Ty.expandFn gs gb)).map (Ty.open βs k))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ k, (υs.map (Ty.open βs k)).map (Ty.expandFn gs gb) =
      (υs.map (Ty.expandFn gs gb)).map (Ty.open βs k))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ k, (υs.map (Ty.open βs k)).map
                              (Ty.expandFn gs gb) =
      (υs.map (Ty.expandFn gs gb)).map (Ty.open βs k))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.open, Ty.expandFn]
  case tuple =>
    intro vs ih k
    simp only [Ty.open, Ty.expandFn, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Ty.open, Ty.expandFn, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih k
    simp only [Ty.open, Ty.expandFn, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Ty.open, Ty.expandFn, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [Ty.open, Ty.expandFn, ihp, ihq, ihf]
  case box =>
    intro v ih k
    simp only [Ty.open, Ty.expandFn, ih]
  case adt =>
    intro T αs vs ih k
    simp only [Ty.open, Ty.expandFn, ih]
  case cons =>
    intro T n vs ws ihv ihw k
    simp only [Ty.open, Ty.expandFn, ihw]
  case bot =>
    intro v ih k
    simp only [Ty.open, Ty.expandFn]
  case fnPtr =>
    intro n C vs v ihs ih k
    simp only [Ty.open, Ty.expandFn, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw k
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false => simp only [Ty.open, Ty.expandFn, ↓reduceIte, Bool.false_eq_true, ihw]
      | true => simp only [Ty.open, Ty.expandFn, ↓reduceIte, ihv]
    · simp only [Ty.open, Ty.expandFn, hs, ↓reduceIte, ihv, ihw]
  case variants =>
    intro T τs V _ ihV k
    rw [Ty.open_variants, Ty.expandFn_variants, Ty.expandFn_variants, Ty.open_variants,
      Variants.map_optMap_comm fun υs hυs => ihV υs hυs k]
  case nil => intro k; rfl
  case cons =>
    intro v vs ih ihs k
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Simplification keeps every inspected lifetime valid. -/
theorem Ty.ValidLifetimes.expandFn {Γ : LftCtx} (s : SymbolicId) (b : Bool)
    (v : Ty) :
    v.ValidLifetimes Γ → (v.expandFn s b).ValidLifetimes Γ := by
  revert Γ
  refine Ty.induct_open (motive := fun v => ∀ {Γ : LftCtx},
      v.ValidLifetimes Γ → (v.expandFn s b).ValidLifetimes Γ)
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants v
  case lit => intro _ _ h; simpa only [Ty.expandFn] using h
  case var => intro _ _ h; simpa only [Ty.expandFn] using h
  case symbolic => intro _ _ _ h; simpa only [Ty.expandFn] using h
  case bot => intro _ _ _ h; simpa only [Ty.expandFn] using h
  case tuple =>
    intro vs ih Γ h
    rw [Ty.ValidLifetimes_tuple] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_tuple]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h v hv)
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    rw [Ty.ValidLifetimes_mutBorrow] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_mutBorrow]
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α v ih Γ h
    rw [Ty.ValidLifetimes_shrBorrow] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_shrBorrow]
    exact ⟨h.1, ih h.2⟩
  case mutLoan =>
    intro α v ih Γ h
    rw [Ty.ValidLifetimes_mutLoan] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_mutLoan]
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro α v ih Γ h
    rw [Ty.ValidLifetimes_shrLoan] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_shrLoan]
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro v ih Γ h
    rw [Ty.ValidLifetimes_box] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_box]
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    rw [Ty.ValidLifetimes_resBorrow] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_resBorrow]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    rw [Ty.ValidLifetimes_resLoan] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_resLoan]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case adt =>
    intro T αs vs ih Γ h
    rw [Ty.ValidLifetimes_adt] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_adt]
    refine ⟨h.1, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h.2 v hv)
  case cons =>
    intro T n ts vs _ ihv Γ h
    rw [Ty.ValidLifetimes_cons] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_cons]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ihv v hv (h v hv)
  case fnPtr =>
    intro n C τs τ ihs ih _ Γ h
    rw [Ty.ValidLifetimes_fnPtr] at h
    rw [Ty.expandFn, Ty.ValidLifetimes_fnPtr]
    refine ⟨h.1, fun w hw => ?_, ih h.2.2⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ihs v hv (h.2.1 v hv)
  case ifThenElse =>
    intro symbol left right ihl ihr Γ h
    rw [Ty.ValidLifetimes_ifThenElse] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simpa only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ihr h.2
      | true => simpa only [Ty.expandFn, ↓reduceIte] using ihl h.1
    · simp only [Ty.expandFn, hs, ↓reduceIte]
      rw [Ty.ValidLifetimes_ifThenElse]
      exact ⟨ihl h.1, ihr h.2⟩
  case variants =>
    intro T τs V _ ihV Γ h
    rw [Ty.ValidLifetimes_variants] at h
    rw [Ty.expandFn_variants, Ty.ValidLifetimes_variants]
    intro υs' hυs' υ' hυ'
    obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    exact ihV υs h₀ υ hυ (h υs h₀ υ hυ)

/-- Simplification does not introduce lifetimes. -/
theorem Ty.lifetimes_expand (gs : SymbolicId) (gb : Bool) (τ : Ty) :
    ∀ x ∈ (τ.expandFn gs gb).lifetimes, x ∈ τ.lifetimes := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ x ∈ (τ.expandFn gs gb).lifetimes,
      x ∈ τ.lifetimes) → ∀ x ∈ (τs.map (Ty.expandFn gs gb)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Tys.mem_foldl_lifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro x hx; simp [Ty.expandFn, Ty.lifetimes] at hx
  | bot v _ => intro x hx; simpa only [Ty.expandFn] using hx
  | tuple τs ih =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n ts vs iht ihv =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes] at hx ⊢
      exact hlist vs ihv x hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Ty.expandFn, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s a b iha ihb =>
      intro x hx
      by_cases hs : gs = s
      · subst s
        cases gb with
        | false =>
            simp only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true] at hx
            simp only [Ty.lifetimes, Finset.mem_union]
            exact Or.inr (ihb x hx)
        | true =>
            simp only [Ty.expandFn, ↓reduceIte] at hx
            simp only [Ty.lifetimes, Finset.mem_union]
            exact Or.inl (iha x hx)
      · simp only [Ty.expandFn, hs, ↓reduceIte, Ty.lifetimes, Finset.mem_union] at hx ⊢
        exact hx.imp (iha x) (ihb x)
  | variants T τs V _ ihV =>
      intro x hx
      rw [Ty.expandFn_variants, Ty.mem_lifetimes_variants] at hx
      obtain ⟨υs', hυs', υ', hυ', hx⟩ := hx
      obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact Ty.mem_lifetimes_variants.mpr ⟨υs, h₀, υ, hυ, ihV υs h₀ υ hυ x hx⟩

/-- Simplification does not introduce lifetimes. -/
theorem Ty.fullLifetimes_expand (gs : SymbolicId) (gb : Bool) (τ : Ty) :
    ∀ x ∈ (τ.expandFn gs gb).fullLifetimes, x ∈ τ.fullLifetimes := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ x ∈ (τ.expandFn gs gb).fullLifetimes,
      x ∈ τ.fullLifetimes) → ∀ x ∈ (τs.map (Ty.expandFn gs gb)).foldl
        (fun acc τ => acc ∪ τ.fullLifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Tys.mem_foldl_fullLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Tys.mem_foldl_fullLifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro x hx; simp [Ty.expandFn, Ty.fullLifetimes] at hx
  | bot v _ => intro x hx; simpa only [Ty.expandFn] using hx
  | tuple τs ih =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n ts vs iht ihv =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist vs ihv x)
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Ty.expandFn, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s a b iha ihb =>
      intro x hx
      by_cases hs : gs = s
      · subst s
        cases gb with
        | false =>
            simp only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true] at hx
            simp only [Ty.fullLifetimes, Finset.mem_union]
            exact Or.inr (ihb x hx)
        | true =>
            simp only [Ty.expandFn, ↓reduceIte] at hx
            simp only [Ty.fullLifetimes, Finset.mem_union]
            exact Or.inl (iha x hx)
      · simp only [Ty.expandFn, hs, ↓reduceIte, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
        exact hx.imp (iha x) (ihb x)
  | variants T τs V _ ihV =>
      intro x hx
      rw [Ty.expandFn_variants, Ty.mem_fullLifetimes_variants] at hx
      rw [Ty.mem_fullLifetimes_variants]
      rcases hx with hx | ⟨υs', hυs', υ', hυ', hx⟩
      · exact Or.inl hx
      · obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact Or.inr ⟨υs, h₀, υ, hυ, ihV υs h₀ υ hυ x hx⟩

end BorrowCheck.BC

end
