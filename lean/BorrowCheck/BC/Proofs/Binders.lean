module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Termination
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.BC.Proofs.VariantsBasic

/-!
# Bound lifetimes: local closure, opening and shifting

Infrastructure for the higher-ranked function pointers of
`doc/BC/04-lifetimes.typ`, § Bound lifetimes and function-pointer binders.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### Local closure -/

@[simp] theorem LftVar.LC_none (A : List Nat) : LftVar.ClosedIn A none := trivial

@[simp] theorem LftVar.LC_free (A : List Nat) (α : Lifetime) :
    LftVar.ClosedIn A (some (.free α)) := trivial

@[simp] theorem LftVar.LC_ofOpt (A : List Nat) (a : Option Lifetime) :
    LftVar.ClosedIn A (LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some α => trivial

@[simp] theorem LftVar.LC_bound_iff (A : List Nat) (b : BoundLft) :
    LftVar.ClosedIn A (some (.bound b)) ↔ ∃ m, A[b.dbId]? = some m ∧ b.varId < m := by
  obtain ⟨d, i⟩ := b
  simp only [LftVar.ClosedIn]
  constructor
  · rintro ⟨hd, hi⟩
    exact ⟨A[d], List.getElem?_eq_getElem hd, hi⟩
  · rintro ⟨m, hm, hi⟩
    obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    exact ⟨hd, hi⟩

/-- Under no binder, a locally closed lifetime is not bound. -/
theorem LftVar.LC_nil_iff {a : Option LftVar} :
    LftVar.ClosedIn [] a ↔ ∀ b, a ≠ some (.bound b) := by
  rcases a with _ | ⟨α⟩ | b
  · simp
  · simp
  · simp

theorem LftVar.LC_nil_exists {a : Option LftVar} (h : LftVar.ClosedIn [] a) :
    ∃ a' : Option Lifetime, a = LftVar.ofOpt a' := by
  rcases a with _ | ⟨α⟩ | b
  · exact ⟨none, rfl⟩
  · exact ⟨some α, rfl⟩
  · exact (LftVar.LC_nil_iff.mp h b rfl).elim

/-- Under no binder, a locally closed present lifetime is free. -/
theorem LftVar.free_of_LC_nil {a : LftVar} (h : LftVar.ClosedIn [] (some a)) :
    ∃ a' : Lifetime, a = .free a' := by
  rcases a with a' | b
  · exact ⟨a', rfl⟩
  · exact (LftVar.LC_nil_iff.mp h b rfl).elim

theorem Tys.LC_iff {A : List Nat} {τs : List Ty} :
    Tys.ClosedIn A τs ↔ ∀ τ ∈ τs, Ty.ClosedIn A τ := by
  induction τs with
  | nil => simp [Tys.ClosedIn]
  | cons τ τs ih => simp [Tys.ClosedIn, ih]

theorem OptTys.LC_iff {A : List Nat} {υs? : Option (List Ty)} :
    OptTys.ClosedIn A υs? ↔ ∀ υs, υs? = some υs → ∀ υ ∈ υs, Ty.ClosedIn A υ := by
  cases υs? with
  | none => simp [OptTys.ClosedIn]
  | some υs => simp [OptTys.ClosedIn, Tys.LC_iff]

theorem Variants.LC_iff {A : List Nat} {V : List (Option (List Ty))} :
    Variants.ClosedIn A V ↔ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.ClosedIn A υ := by
  induction V with
  | nil => simp [Variants.ClosedIn]
  | cons υs? V ih =>
      simp only [Variants.ClosedIn, ih, OptTys.LC_iff, List.mem_cons]
      constructor
      · rintro ⟨h₀, h⟩ υs (he | hmem)
        · exact h₀ υs he.symm
        · exact h υs hmem
      · intro h
        exact ⟨fun υs he => h υs (Or.inl he.symm), fun υs hmem => h υs (Or.inr hmem)⟩

/-- A closed lifetime is the optional free lifetime it denotes. -/
theorem LftVar.ofOpt_toFree?_of_closed {a : Option LftVar} (h : LftVar.Closed a) :
    LftVar.ofOpt (LftVar.toFree? a) = a := by
  rcases a with _ | ⟨α⟩ | b
  · rfl
  · rfl
  · exact (LftVar.LC_nil_iff.mp h b rfl).elim

/-! ### Opening and closedness -/

/-- If opening the binder at depth `A.length` with `n` lifetimes yields a lifetime
    closed under `A`, the lifetime was closed under `A` and the binder. -/
theorem LftVar.closedIn_of_openLft {A : List Nat} {n : Nat}
    {βs : List (Option Lifetime)} (hβ : βs.length = n) {a : Option LftVar}
    (h : LftVar.ClosedIn A (a.bind (LftVar.open βs A.length))) :
    LftVar.ClosedIn (A ++ [n]) a := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [Option.bind_some, LftVar.open] at h
    simp only [LftVar.ClosedIn]
    by_cases hd : d = A.length
    · subst hd
      simp only [ite_true] at h
      rcases hβi : βs[i]? with _ | β
      · rw [hβi] at h
        simp [LftVar.ClosedIn] at h
      · obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hβi
        refine ⟨by simp, ?_⟩
        simp only [List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]
        omega
    · rw [ite_eq_right hd] at h
      simp only [LftVar.ClosedIn] at h
      obtain ⟨hd', hi⟩ := h
      refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_left hd']
      exact hi

/-- `LftVar.closedIn_of_openLft`, for a value. -/
theorem Ty.closedIn_of_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    ∀ (A : List Nat), (τ.open βs A.length).ClosedIn A → τ.ClosedIn (A ++ [n]) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), (τ.open βs A.length).ClosedIn A →
      τ.ClosedIn (A ++ [n]))
    (motive_2 := fun τs => ∀ (A : List Nat),
      Tys.ClosedIn A (τs.map (Ty.open βs A.length)) → Tys.ClosedIn (A ++ [n]) τs)
    (motive_3 := fun V => ∀ (A : List Nat),
      Variants.ClosedIn A (V.map (Option.map (List.map (Ty.open βs A.length)))) →
        Variants.ClosedIn (A ++ [n]) V)
    (motive_4 := fun υs? => ∀ (A : List Nat),
      OptTys.ClosedIn A (υs?.map (List.map (Ty.open βs A.length))) →
        OptTys.ClosedIn (A ++ [n]) υs?)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.ClosedIn]
  case tuple =>
    intro τs ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ih A h.2⟩
  case box | bot =>
    intros
    rename_i ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1,
      LftVar.closedIn_of_openLft hβ h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.closedIn_of_openLft hβ h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    refine ⟨fun a ha => LftVar.closedIn_of_openLft hβ (h.1 _ (List.mem_map_of_mem ha)),
      ih A h.2⟩
  case cons =>
    intro T m τs υs ih ihυ A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨ih A h.1, ihυ A h.2⟩
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.open, Ty.ClosedIn, LftVarConstraint.open,
      List.forall_mem_map] at h ⊢
    refine ⟨fun c hc => ⟨LftVar.closedIn_of_openLft (A := m :: A) hβ (h.1 c hc).1,
      LftVar.closedIn_of_openLft (A := m :: A) hβ (h.1 c hc).2⟩,
      ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V ih ihV A h
    simp only [Ty.open_variants, Ty.ClosedIn] at h ⊢
    exact ⟨ih A h.1, ihV A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro υs? V ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩
  case none => intros; trivial
  case some =>
    intro υs ih A h
    exact ih A h

/-! ### Induction through function-pointer binders -/

/-- Induction over BC values which, in the function-pointer case, provides the
    induction hypothesis for the bodies opened with arbitrary lifetimes (opening
    preserves `Ty.size`), as well as for the bodies themselves. -/
theorem Ty.induct_open {motive : Ty → Prop}
    (lit : ∀ l, motive (.lit l))
    (var : ∀ name, motive (.var name))
    (mutBorrow : ∀ α τ_p τ_c,
      motive τ_p → motive τ_c → motive (.mutBorrow α τ_p τ_c))
    (mutLoan : ∀ α τ, motive τ → motive (.mutLoan α τ))
    (shrBorrow : ∀ α τ, motive τ → motive (.shrBorrow α τ))
    (shrLoan : ∀ α τ, motive τ → motive (.shrLoan α τ))
    (resBorrow : ∀ α τ_p β τ_f,
      motive τ_p → motive τ_f → motive (.resBorrow α τ_p β τ_f))
    (resLoan : ∀ α τ_p τ_c β τ_f,
      motive τ_p → motive τ_c → motive τ_f → motive (.resLoan α τ_p τ_c β τ_f))
    (box : ∀ τ, motive τ → motive (.box τ))
    (tuple : ∀ τs, (∀ τ ∈ τs, motive τ) → motive (.tuple τs))
    (adt : ∀ T αs τs, (∀ τ ∈ τs, motive τ) → motive (.adt T αs τs))
    (cons : ∀ T n τs υs, (∀ τ ∈ τs, motive τ) → (∀ υ ∈ υs, motive υ) →
      motive (.cons T n τs υs))
    (bot : ∀ τ, motive τ → motive (.bot τ))
    (fnPtr : ∀ n C τs τ, (∀ τ' ∈ τs, motive τ') → motive τ →
      (∀ (k : Nat) (βs : List (Option Lifetime)),
        (∀ τ' ∈ τs, motive (τ'.open βs k)) ∧ motive (τ.open βs k)) →
      motive (.fnPtr n C τs τ))
    (symbolic : ∀ s l, motive (.symbolic s l))
    (ifThenElse : ∀ s τ₀ τ₁,
      motive τ₀ → motive τ₁ → motive (.ifThenElse s τ₀ τ₁))
    (variants : ∀ T τs V, (∀ τ ∈ τs, motive τ) →
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, motive υ) → motive (.variants T τs V)) :
    ∀ τ, motive τ := by
  intro τ
  induction hsz : τ.size using Nat.strong_induction_on generalizing τ with
  | _ m ih =>
    have IH : ∀ τ' : Ty, τ'.size < τ.size → motive τ' :=
      fun τ' h => ih τ'.size (hsz ▸ h) τ' rfl
    cases τ with
    | lit l => exact lit l
    | var a => exact var a
    | tuple τs =>
        exact tuple τs fun τ' h => IH τ' (by
          have := Tys.size_lt_of_mem h; simp only [Ty.size]; omega)
    | mutBorrow α τ_p τ_c =>
        exact mutBorrow α τ_p τ_c (IH τ_p (by simp only [Ty.size]; omega))
          (IH τ_c (by simp only [Ty.size]; omega))
    | shrBorrow α τ₀ => exact shrBorrow α τ₀ (IH τ₀ (by simp only [Ty.size]; omega))
    | mutLoan α τ₀ => exact mutLoan α τ₀ (IH τ₀ (by simp only [Ty.size]; omega))
    | shrLoan α τ₀ => exact shrLoan α τ₀ (IH τ₀ (by simp only [Ty.size]; omega))
    | resBorrow α τ_p β τ_f =>
        exact resBorrow α τ_p β τ_f (IH τ_p (by simp only [Ty.size]; omega))
          (IH τ_f (by simp only [Ty.size]; omega))
    | resLoan α τ_p τ_c β τ_f =>
        exact resLoan α τ_p τ_c β τ_f (IH τ_p (by simp only [Ty.size]; omega))
          (IH τ_c (by simp only [Ty.size]; omega)) (IH τ_f (by simp only [Ty.size]; omega))
    | box τ₀ => exact box τ₀ (IH τ₀ (by simp only [Ty.size]; omega))
    | adt T αs τs =>
        exact adt T αs τs fun τ' h => IH τ' (by
          have := Tys.size_lt_of_mem h; simp only [Ty.size]; omega)
    | cons T n τs υs =>
        exact cons T n τs υs
          (fun τ' h => IH τ' (by
            have := Tys.size_lt_of_mem h; simp only [Ty.size]; omega))
          (fun υ h => IH υ (by
            have := Tys.size_lt_of_mem h; simp only [Ty.size]; omega))
    | bot τ₀ => exact bot τ₀ (IH τ₀ (by simp only [Ty.size]; omega))
    | fnPtr n C τs τ₀ =>
        refine fnPtr n C τs τ₀
          (fun τ' h => IH τ' (by
            have := Tys.size_lt_of_mem h; simp only [Ty.size]; omega))
          (IH τ₀ (by simp only [Ty.size]; omega))
          (fun k βs => ⟨fun τ' h => IH _ ?_, IH _ ?_⟩)
        · have := Tys.size_lt_of_mem h
          simp only [Ty.size, Ty.size_openLft]; omega
        · simp only [Ty.size, Ty.size_openLft]; omega
    | symbolic s l => exact symbolic s l
    | ifThenElse s τ₀ τ₁ =>
        exact ifThenElse s τ₀ τ₁ (IH τ₀ (by simp only [Ty.size]; omega))
          (IH τ₁ (by simp only [Ty.size]; omega))
    | variants T τs V =>
        exact variants T τs V
          (fun τ' h => IH τ' (by
            have := Tys.size_lt_of_mem h; simp only [Ty.size]; omega))
          (fun υs hυs υ h => IH υ (by
            have := Variants.size_lt_of_mem hυs
            have := Tys.size_lt_of_mem h; simp only [Ty.size]; omega))

/-! ### Fresh lifetimes -/

instance : Infinite Lifetime :=
  Infinite.of_injective Lifetime.mk (fun _ _ h => Lifetime.mk.inj h)

/-- There are arbitrarily many distinct lifetimes outside any finite set: the
    cofinitely quantified premises of `Subtype-FnPtr` always have an instance. -/
theorem Lifetime.exists_fresh_list (L : Finset Lifetime) (n : Nat) :
    ∃ βs : List Lifetime, βs.length = n ∧ βs.Nodup ∧ ∀ β ∈ βs, β ∉ L := by
  induction n generalizing L with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ n ih =>
      obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset L
      obtain ⟨βs, hlen, hnd, hfresh⟩ := ih (insert β L)
      refine ⟨β :: βs, by simp [hlen], List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hmem
        exact hfresh β hmem (Finset.mem_insert_self β L)
      · intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hβ
        · exact fun hL => hfresh γ hγ (Finset.mem_insert_of_mem hL)

/-- A cofinitely quantified premise has an instance. -/
theorem Lifetime.exists_of_cofinite {L : Finset Lifetime} {n : Nat}
    {P : List Lifetime → Prop}
    (h : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) → P βs) :
    ∃ βs : List Lifetime, P βs := by
  obtain ⟨βs, hlen, hnd, hfresh⟩ := Lifetime.exists_fresh_list L n
  exact ⟨βs, h βs hlen hnd hfresh⟩


/-- Structural induction over BC values with one induction hypothesis for
    every component of a tuple. -/
theorem Ty.induct {motive : Ty → Prop}
    (lit : ∀ l, motive (.lit l))
    (var : ∀ name, motive (.var name))
    (mutBorrow : ∀ α τ_p τ_c,
      motive τ_p → motive τ_c → motive (.mutBorrow α τ_p τ_c))
    (mutLoan : ∀ α τ, motive τ → motive (.mutLoan α τ))
    (shrBorrow : ∀ α τ, motive τ → motive (.shrBorrow α τ))
    (shrLoan : ∀ α τ, motive τ → motive (.shrLoan α τ))
    (resBorrow : ∀ α τ_p β τ_f,
      motive τ_p → motive τ_f → motive (.resBorrow α τ_p β τ_f))
    (resLoan : ∀ α τ_p τ_c β τ_f,
      motive τ_p → motive τ_c → motive τ_f → motive (.resLoan α τ_p τ_c β τ_f))
    (box : ∀ τ, motive τ → motive (.box τ))
    (tuple : ∀ τs, (∀ τ ∈ τs, motive τ) → motive (.tuple τs))
    (adt : ∀ T αs τs, (∀ τ ∈ τs, motive τ) → motive (.adt T αs τs))
    (cons : ∀ T n τs υs, (∀ τ ∈ τs, motive τ) → (∀ υ ∈ υs, motive υ) →
      motive (.cons T n τs υs))
    (bot : ∀ τ, motive τ → motive (.bot τ))
    (fnPtr : ∀ n C τs τ, (∀ τ' ∈ τs, motive τ') → motive τ → motive (.fnPtr n C τs τ))
    (symbolic : ∀ s l, motive (.symbolic s l))
    (ifThenElse : ∀ s τ₀ τ₁,
      motive τ₀ → motive τ₁ → motive (.ifThenElse s τ₀ τ₁))
    (variants : ∀ T τs V, (∀ τ ∈ τs, motive τ) →
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, motive υ) → motive (.variants T τs V)) :
    ∀ τ, motive τ :=
  Ty.rec
    (motive_2 := fun τs => ∀ τ ∈ τs, motive τ)
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, motive υ)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ υ ∈ υs, motive υ)
    lit var mutBorrow mutLoan shrBorrow shrLoan resBorrow resLoan box tuple
    (fun T αs τs ih => adt T αs τs ih)
    (fun T n τs υs ihτ ihυ => cons T n τs υs ihτ ihυ)
    bot (fun n C τs τ ihs ih => fnPtr n C τs τ ihs ih) symbolic ifThenElse
    (fun T τs V ihτ ihV => variants T τs V ihτ ihV)
    (by intro τ hmem; simp at hmem)
    (by
      intro head tail ihHead ihTail τ hmem
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
          subst heq
          exact ihHead
      | inr htail =>
          exact ihTail τ htail)
    (by intro υs hmem; simp at hmem)
    (by
      intro head tail ihHead ihTail υs hmem
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl heq => exact ihHead υs heq.symm
      | inr htail => exact ihTail υs htail)
    (by intro υs h; simp at h)
    (by
      intro val ih υs h
      simp only [Option.some.injEq] at h
      subst h
      exact ih)

end BorrowCheck.BC

end
