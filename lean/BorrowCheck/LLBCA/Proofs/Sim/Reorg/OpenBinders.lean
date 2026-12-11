module

public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.Tactics.SubstFree
public import BorrowCheck.BC.Proofs.VariantsPointwise

/-! # Opening function-pointer binders at arbitrary fresh lifetimes

The judgements that look inside a function pointer open its binder with *some*
fresh lifetimes `β⃗`. Since these judgements are invariant under renaming the
lifetimes that do not occur in the context nor in the type, they hold for
*every* other choice of fresh lifetimes. This file states this for the lifetime
validity judgement `Γ ⊢ valid(τ)`, by renaming the witnesses. Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- `Γ ∪ {β⃗}` makes exactly the lifetimes `β⃗` live in addition to those of `Γ`. -/
theorem BC.LftCtx.live_addLives (Γ : BC.LftCtx) (βs : List Lifetime) :
    (Γ.addLives βs).live = Γ.live ∪ βs.toFinset := by
  simp [BorrowCheck.BC.LftCtx.addLives, BorrowCheck.BC.LftCtx.extend,
    BorrowCheck.BC.LftCtx.kill]

theorem BC.LftLive.addLives_iff {Γ : BC.LftCtx} {βs : List Lifetime} {α : Lifetime} :
    BC.LftLive (Γ.addLives βs) α ↔ BC.LftLive Γ α ∨ α ∈ βs := by
  simp only [BorrowCheck.BC.LftLive, BC.LftCtx.live_addLives, Finset.mem_union,
    List.mem_toFinset]

/-- Validity is preserved along a lifetime renaming sending live lifetimes to
    live lifetimes. -/
theorem BC.Ty.ValidLifetimes.rename {Γ Γ' : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α)) {τ : BC.Ty}
    (h : τ.ValidLifetimes Γ) : (τ.substLifetimes σ).ValidLifetimes Γ' := by
  rw [BorrowCheck.BC.Ty.substLifetimes_eq_mapOpt]
  refine BorrowCheck.BC.Ty.ValidLifetimes.mapOpt (fun a ha => ?_) τ h
  cases a with
  | none => exact BorrowCheck.BC.LftValid_none
  | some a =>
      exact BorrowCheck.BC.LftValid_some.mpr (hlive a (BorrowCheck.BC.LftValid_some.mp ha))

theorem BC.LftVarConstraint.AllValid.rename {Γ Γ' : BC.LftCtx}
    {σ : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α)) {C : List BC.LftVarConstraint}
    (h : BC.LftVarConstraint.AllValid Γ C) :
    BC.LftVarConstraint.AllValid Γ' (BC.LftVarConstraint.substLifetimes σ C) := by
  have hopt : ∀ a : Option Lifetime, BC.LftValid Γ a → BC.LftValid Γ' (a.map σ) := by
    intro a ha
    rcases a with _ | a
    · exact BorrowCheck.BC.LftValid_none
    · exact BorrowCheck.BC.LftValid_some.mpr (hlive a (BorrowCheck.BC.LftValid_some.mp ha))
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := BorrowCheck.BC.LftVarConstraint.mem_substLifetimes.mp hc
  obtain ⟨α, β, hc, hα, hβ⟩ := h c₀ hc₀
  subst hc
  exact ⟨α.map σ, β.map σ, by simp only [BorrowCheck.BC.LftVar.map_rename_bind],
    hopt _ hα, hopt _ hβ⟩

/-- The body conditions of `Γ ⊢ valid(fn_ptr)` at given opening lifetimes. -/
def BC.FnPtrValidAt (Γ : BC.LftCtx) (C : List BC.LftVarConstraint) (τs : List BC.Ty)
    (τ : BC.Ty) (βs : List Lifetime) : Prop :=
  BC.LftVarConstraint.AllValid (Γ.addLives βs)
      (BC.LftVarConstraint.open (βs.map some) 0 C) ∧
    BC.Tys.ValidLifetimes (Γ.addLives βs) (τs.map (·.open (βs.map some))) ∧
    (τ.open (βs.map some)).ValidLifetimes (Γ.addLives βs)

/-- The (not necessarily injective) map sending `γs[i]` to `βs[i]` and fixing
    the other lifetimes. Proof-only. -/
def BC.Lifetime.listMap (γs βs : List Lifetime) (x : Lifetime) : Lifetime :=
  match γs.idxOf? x with
  | some i => βs.getD i x
  | none => x

theorem BC.Lifetime.listMap_of_not_mem {γs βs : List Lifetime} {x : Lifetime}
    (hx : x ∉ γs) : BC.Lifetime.listMap γs βs x = x := by
  simp [BC.Lifetime.listMap, List.idxOf?_eq_none_iff.mpr hx]

theorem BC.Lifetime.map_listMap {γs βs : List Lifetime} (hnd : γs.Nodup)
    (hlen : γs.length = βs.length) : γs.map (BC.Lifetime.listMap γs βs) = βs := by
  apply List.ext_getElem (by simpa using hlen)
  intro i hi hi'
  simp only [List.getElem_map, BC.Lifetime.listMap]
  rw [List.idxOf?_eq_some_iff.mpr ⟨by simpa using hi, rfl, fun j hj heq => by
    have := (hnd.getElem_inj_iff (hi := by simp at hi; omega) (hj := by simpa using hi)).mp heq
    omega⟩]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- A lifetime valid in `Γ` stays valid in `Γ ∪ {βs}`. -/
theorem BC.LftValidV.addLives {Γ : BC.LftCtx} {βs : List Lifetime} {α : Option BC.LftVar}
    (h : BC.LftValidV Γ α) : BC.LftValidV (Γ.addLives βs) α := by
  rcases α with _ | (a | b)
  · exact BorrowCheck.BC.LftValidV_none
  · exact BorrowCheck.BC.LftValidV_free.mpr
      (BC.LftLive.addLives_iff.mpr (Or.inl (BorrowCheck.BC.LftValidV_free.mp h)))
  · exact BorrowCheck.BC.LftValidV_bound

/-- The opening lifetimes `βs` are valid in `Γ ∪ {βs}`. -/
theorem BC.LftValidV.opening_addLives {Γ : BC.LftCtx} {βs : List Lifetime} :
    ∀ β ∈ βs.map some, BC.LftValidV (Γ.addLives βs) (BC.LftVar.ofOpt β) := by
  intro β hβ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  exact BorrowCheck.BC.LftValidV_free.mpr (BC.LftLive.addLives_iff.mpr (Or.inr hb))

/-- `Γ ⊢ valid(fn_ptr)` holds at *every* choice of opening lifetimes `βs` at
    which the opened constraints are closed: the opened body only mentions the
    lifetimes of the type, which are valid, and the opening lifetimes, which are
    made live. -/
theorem BC.Ty.ValidLifetimes.fnPtr_at {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ : BC.Ty}
    (h : (BC.Ty.fnPtr n C τs τ).ValidLifetimes Γ) {βs : List Lifetime}
    (hCl : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs.map some) 0 C)) :
    BC.FnPtrValidAt Γ C τs τ βs := by
  obtain ⟨hC, hτs, hτ⟩ := BorrowCheck.BC.Ty.ValidLifetimes_fnPtr.mp h
  have hopen : ∀ (k : Nat) (σ : BC.Ty), σ.ValidLifetimes Γ →
      (σ.open (βs.map some) k).ValidLifetimes (Γ.addLives βs) := fun k σ hσ =>
    BorrowCheck.BC.Ty.allLifetimes_openLft (fun _ hα => BC.LftValidV.addLives hα)
      BC.LftValidV.opening_addLives σ hσ k
  have hvar : ∀ x : Option BC.LftVar, BC.LftValidV Γ x → BC.LftVar.Closed
      (x.bind (BC.LftVar.open (βs.map some) 0)) →
      BC.LftValid (Γ.addLives βs) (BC.LftVar.toFree? (x.bind (BC.LftVar.open (βs.map some) 0))) := by
    intro x hx hcl
    have hv : BC.LftValidV (Γ.addLives βs) (x.bind (BC.LftVar.open (βs.map some) 0)) := by
      rcases BorrowCheck.BC.LftVar.bind_openLft_cases 0 (βs.map some) x with he | ⟨β, hβ, he⟩
      · rw [he]
        exact BC.LftValidV.addLives hx
      · rw [he]
        exact BC.LftValidV.opening_addLives β hβ
    rw [← BorrowCheck.BC.LftVar.ofOpt_toFree?_of_closed hcl] at hv
    exact BorrowCheck.BC.LftValidV_ofOpt.mp hv
  refine ⟨?_, ?_, hopen 0 τ hτ⟩
  · intro c hc
    have hcl := hCl c hc
    simp only [BorrowCheck.BC.LftVarConstraint.open,
      List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    refine ⟨_, _, ?_, hvar _ (hC c₀ hc₀).1 hcl.1, hvar _ (hC c₀ hc₀).2 hcl.2⟩
    simp only [BorrowCheck.BC.LftVar.monadLift_eq_ofOpt,
      BorrowCheck.BC.LftVar.ofOpt_toFree?_of_closed hcl.1,
      BorrowCheck.BC.LftVar.ofOpt_toFree?_of_closed hcl.2]
  · intro σ' hσ'
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
    exact hopen 0 σ (hτs σ hσ)

/-- Introduction of `Γ ⊢ valid(fn_ptr)` at some fresh opening lifetimes. -/
theorem BC.Ty.ValidLifetimes.fnPtr_intro {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ : BC.Ty} {βs : List Lifetime}
    (hβ : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes))
    (h : BC.FnPtrValidAt Γ C τs τ βs) :
    (BC.Ty.fnPtr n C τs τ).ValidLifetimes Γ := by
  have hback : ∀ a ∈ (BC.Ty.fnPtr n C τs τ).lifetimes,
      BC.LftLive (Γ.addLives βs) a → BC.LftLive Γ a := fun a ha hl =>
    (BC.LftLive.addLives_iff.mp hl).resolve_right
      fun hb => hβ.not_mem hb (Finset.mem_union_right _ ha)
  have hval : ∀ σ : BC.Ty, (∀ a ∈ σ.lifetimes, a ∈ (BC.Ty.fnPtr n C τs τ).lifetimes) →
      (σ.open (βs.map some)).ValidLifetimes (Γ.addLives βs) →
      σ.ValidLifetimes Γ := by
    intro σ hsub hσ
    rw [BorrowCheck.BC.Ty.allValidLifetimes_iff_lifetimes] at hσ ⊢
    exact fun a ha => hback a (hsub a ha)
      (hσ a ((BorrowCheck.BC.Ty.mem_lifetimes_openLft βs σ 0 a).1 ha))
  obtain ⟨hCv, hτsv, hτv⟩ := BorrowCheck.BC.Ty.lifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  have hend : ∀ c ∈ C, ∀ x : Option BC.LftVar,
      (x = c.shorter ∨ x = c.longer) →
      (∃ α : Option Lifetime, x.bind (BC.LftVar.open (βs.map some) 0) = BC.LftVar.ofOpt α ∧
        BC.LftValid (Γ.addLives βs) α) → BC.LftValidV Γ x := by
    intro c hc x hx ⟨α, he, hα⟩
    rcases x with _ | (a | b)
    · exact BorrowCheck.BC.LftValidV_none
    · simp only [Option.bind_some, BorrowCheck.BC.LftVar.open] at he
      have ha : α = some a := by
        rcases α with _ | α
        · cases he
        · simp only [BorrowCheck.BC.LftVar.ofOpt, Option.map_some, Option.some.injEq,
            BorrowCheck.BC.LftVar.free.injEq] at he
          rw [he]
      subst ha
      refine BorrowCheck.BC.LftValidV_free.mpr
        (hback a (hCv a ?_) (BorrowCheck.BC.LftValid_some.mp hα))
      refine BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, ?_⟩
      rcases hx with hx | hx
      · exact Or.inl (by
          rw [← hx]
          simp [BorrowCheck.BC.LftVar.freeLifetimes, BorrowCheck.BC.LftVar.toFree?])
      · exact Or.inr (by
          rw [← hx]
          simp [BorrowCheck.BC.LftVar.freeLifetimes, BorrowCheck.BC.LftVar.toFree?])
    · exact BorrowCheck.BC.LftValidV_bound
  refine BorrowCheck.BC.Ty.ValidLifetimes_fnPtr.mpr ⟨fun c hc => ?_, fun τ' hτ' => ?_, ?_⟩
  · have hmem : (⟨c.shorter.bind (BC.LftVar.open (βs.map some) 0),
        c.longer.bind (BC.LftVar.open (βs.map some) 0)⟩ : BC.LftVarConstraint) ∈
        BC.LftVarConstraint.open (βs.map some) 0 C := List.mem_map_of_mem hc
    obtain ⟨α, β, he, hα, hβ'⟩ := h.1 _ hmem
    simp only [BorrowCheck.BC.LftVarConstraint.mk.injEq,
      BorrowCheck.BC.LftVar.monadLift_eq_ofOpt] at he
    exact ⟨hend c hc _ (Or.inl rfl) ⟨α, he.1, hα⟩, hend c hc _ (Or.inr rfl) ⟨β, he.2, hβ'⟩⟩
  · exact hval τ' (hτsv τ' hτ') (h.2.1 _ (List.mem_map_of_mem hτ'))
  · exact hval τ hτv h.2.2

/-- Renaming the free lifetimes preserves the closedness of a type. -/
theorem BC.Ty.ClosedIn.substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (τ : BC.Ty) {A : List Nat}, τ.ClosedIn A → (τ.substLifetimes σ).ClosedIn A := by
  have hl : ∀ {A : List Nat} {τs : List BC.Ty},
      (∀ τ ∈ τs, ∀ {A : List Nat}, τ.ClosedIn A → (τ.substLifetimes σ).ClosedIn A) →
      BC.Tys.ClosedIn A τs → BC.Tys.ClosedIn A (τs.map (BC.Ty.substLifetimes σ)) := by
    intro A τs ih h
    rw [BorrowCheck.BC.Tys.LC_iff] at h ⊢
    intro υ hυ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hυ
    exact ih τ hτ (h τ hτ)
  have hv : ∀ {A : List Nat} {α : Option BC.LftVar}, BC.LftVar.ClosedIn A α →
      BC.LftVar.ClosedIn A (α.map (BC.LftVar.rename σ)) :=
    fun h => BorrowCheck.BC.LftVar.closedIn_map_rename.mpr h
  intro τ
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit => intro A h; simpa only [BorrowCheck.BC.Ty.substLifetimes] using h
  | var => intro A h; simpa only [BorrowCheck.BC.Ty.substLifetimes] using h
  | symbolic => intro A h; simpa only [BorrowCheck.BC.Ty.substLifetimes] using h
  | tuple τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact hl ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp h.2.1, ihc h.2.2.1, hv h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp h.2.1, hv h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ih h
  | bot τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      refine ⟨fun α hα => ?_, hl ih h.2⟩
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact hv (h.1 β hβ)
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hl ihτ h.1, hl ihυ h.2⟩
  | fnPtr n C τs τ ihs ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      refine ⟨fun c hc => ?_, hl ihs h.2.1, ih h.2.2⟩
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ⟨hv (h.1 c₀ hc₀).1, hv (h.1 c₀ hc₀).2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [BorrowCheck.BC.Ty.substLifetimes, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V ihτ ihV =>
      intro A h
      rw [BorrowCheck.BC.Ty.substLifetimes_variants]
      simp only [BorrowCheck.BC.Ty.ClosedIn, BorrowCheck.BC.Variants.LC_iff] at h ⊢
      exact ⟨hl ihτ h.1, BorrowCheck.BC.Variants.forall_map_optMap_of
        (fun υs hυs υ hυ hc => ihV υs hυs υ hυ hc) h.2⟩

private theorem foldl_typeVars_map {f : BC.Ty → BC.Ty} :
    ∀ (τs : List BC.Ty) (acc : Finset String), (∀ τ ∈ τs, (f τ).allTypeVars = τ.allTypeVars) →
      (τs.map f).foldl (fun acc τ => acc ∪ τ.allTypeVars) acc =
        τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) acc
  | [], _, _ => rfl
  | τ :: τs, acc, h => by
      simp only [List.map_cons, List.foldl_cons, h τ List.mem_cons_self]
      exact foldl_typeVars_map τs _ (fun σ hσ => h σ (List.mem_cons_of_mem _ hσ))

/-- Opening a binder does not change the type variables. -/
theorem BC.Ty.allTypeVars_openLft (βs : List (Option Lifetime)) :
    ∀ (τ : BC.Ty) (k : Nat), (τ.open βs k).allTypeVars = τ.allTypeVars := by
  intro τ
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit => intro k; simp only [BorrowCheck.BC.Ty.open]
  | var => intro k; simp only [BorrowCheck.BC.Ty.open]
  | symbolic => intro k; simp only [BorrowCheck.BC.Ty.open]
  | tuple τs ih =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars]
      exact foldl_typeVars_map τs ∅ (fun τ hτ => ih τ hτ k)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ihp k, ihc k]
  | shrBorrow α τ ih =>
      intro k; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ih k]
  | mutLoan α τ ih =>
      intro k; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ih k]
  | shrLoan α τ ih =>
      intro k; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ih k]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ihp k, ihc k,
        ihf k]
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ihp k, ihf k]
  | box τ ih =>
      intro k; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ih k]
  | bot τ ih =>
      intro k; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars]
      exact foldl_typeVars_map τs ∅ (fun τ hτ => ih τ hτ k)
  | cons T n τs υs ihτ ihυ =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars]
      rw [foldl_typeVars_map τs ∅ (fun τ hτ => ihτ τ hτ k),
        foldl_typeVars_map υs ∅ (fun υ hυ => ihυ υ hυ k)]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ih (k + 1)]
      rw [foldl_typeVars_map τs ∅ (fun τ hτ => ihs τ hτ (k + 1))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.allTypeVars, ih₀ k, ih₁ k]
  | variants T τs V ihτ ihV =>
      intro k
      rw [BorrowCheck.BC.Ty.open_variants, BorrowCheck.BC.Ty.allTypeVars_variants,
        BorrowCheck.BC.Ty.allTypeVars_variants, foldl_typeVars_map τs ∅ (fun τ hτ => ihτ τ hτ k),
        BorrowCheck.BC.Variants.unionMap_map_optMap]
      congr 1
      apply BorrowCheck.BC.Variants.unionMap_congr
      intro υs hυs
      exact foldl_typeVars_map υs ∅ (fun υ hυ => ihV υs hυs υ hυ k)

theorem BC.Ty.allTypeVars_openBody (βs : List (Option Lifetime)) (τ : BC.Ty) :
    (τ.open βs).allTypeVars = τ.allTypeVars :=
  BC.Ty.allTypeVars_openLft βs τ 0

/-- Validity in two contexts gives validity in any context making live the
    lifetimes live in both (e.g. their intersection, or a larger context). -/
theorem BC.Ty.ValidLifetimes.of_both :
    ∀ (τ : BC.Ty) {Γ₁ Γ₂ Γ₃ : BC.LftCtx},
      (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ α → BC.LftLive Γ₃ α) →
      τ.ValidLifetimes Γ₁ → τ.ValidLifetimes Γ₂ → τ.ValidLifetimes Γ₃ := by
  intro τ Γ₁ Γ₂ Γ₃ hmap h₁ h₂
  rw [BorrowCheck.BC.Ty.allValidLifetimes_iff_lifetimes] at h₁ h₂ ⊢
  exact fun a ha => hmap a (h₁ a ha) (h₂ a ha)

/-! ### Opening preserves closedness -/

theorem BC.LftVar.closedIn_openLft {A : List Nat} {βs : List Lifetime} {n : Nat}
    (hβ : βs.length = n) {a : Option BC.LftVar} (h : BC.LftVar.ClosedIn (A ++ [n]) a) :
    BC.LftVar.ClosedIn A (a.bind (BC.LftVar.open (βs.map some) A.length)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [Option.bind_some, BorrowCheck.BC.LftVar.open]
    simp only [BorrowCheck.BC.LftVar.ClosedIn] at h
    obtain ⟨hdA, hi⟩ := h
    by_cases hd : d = A.length
    · subst hd
      have hi' : i < βs.length := by
        rw [hβ]
        simpa [List.getElem_append_right] using hi
      simp only [if_true, List.getElem?_map, List.getElem?_eq_getElem hi',
        Option.map_some, BorrowCheck.BC.LftVar.ofOpt]
      trivial
    · rw [if_neg hd]
      simp only [BorrowCheck.BC.LftVar.ClosedIn]
      rcases Nat.lt_or_gt_of_ne hd with hd | hd
      · exact ⟨hd, by rwa [List.getElem_append_left hd] at hi⟩
      · simp only [List.length_append, List.length_singleton] at hdA
        omega

/-- Opening the outermost binder (at depth `A.length`) of a type closed under
    `A ++ [n]` with `n` free lifetimes gives a type closed under `A`. -/
theorem BC.Ty.closedIn_openLft {βs : List Lifetime} {n : Nat} (hβ : βs.length = n) :
    ∀ (τ : BC.Ty) (A : List Nat), τ.ClosedIn (A ++ [n]) →
      (τ.open (βs.map some) A.length).ClosedIn A := by
  have hl : ∀ {τs : List BC.Ty} {A : List Nat},
      (∀ τ ∈ τs, ∀ (A : List Nat), τ.ClosedIn (A ++ [n]) →
        (τ.open (βs.map some) A.length).ClosedIn A) →
      BC.Tys.ClosedIn (A ++ [n]) τs →
      BC.Tys.ClosedIn A (τs.map (BC.Ty.open (βs.map some) A.length)) := by
    intro τs A ih h
    rw [BorrowCheck.BC.Tys.LC_iff] at h ⊢
    intro υ hυ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hυ
    exact ih τ hτ A (h τ hτ)
  have hv := fun {A : List Nat} {a : Option BC.LftVar} (h : BC.LftVar.ClosedIn (A ++ [n]) a) =>
    BC.LftVar.closedIn_openLft (A := A) hβ h
  intro τ
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit => intro A _; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn]
  | var => intro A _; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn]
  | symbolic => intro A _; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn]
  | tuple τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact hl ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp A h.2.1, ihc A h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih A h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih A h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih A h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp A h.2.1, ihc A h.2.2.1, hv h.2.2.2.1, ihf A h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp A h.2.1, hv h.2.2.1, ihf A h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ih A h
  | bot τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ih A h
  | adt T αs τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      refine ⟨fun α hα => ?_, hl ih h.2⟩
      obtain ⟨β, hβ', rfl⟩ := List.mem_map.mp hα
      exact hv (h.1 β hβ')
  | cons T m τs υs ihτ ihυ =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨hl ihτ h.1, hl ihυ h.2⟩
  | fnPtr m C τs τ ihs ih =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn,
        BorrowCheck.BC.LftVarConstraint.open, List.forall_mem_map] at h ⊢
      refine ⟨fun c hc => ⟨hv (A := m :: A) (h.1 c hc).1, hv (A := m :: A) (h.1 c hc).2⟩,
        hl (A := m :: A) ihs h.2.1, ih (m :: A) h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.ClosedIn] at h ⊢
      exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  | variants T τs V ihτ ihV =>
      intro A h
      rw [BorrowCheck.BC.Ty.open_variants]
      simp only [BorrowCheck.BC.Ty.ClosedIn, BorrowCheck.BC.Variants.LC_iff] at h ⊢
      exact ⟨hl ihτ h.1, BorrowCheck.BC.Variants.forall_map_optMap_of
        (fun υs hυs υ hυ hc => ihV υs hυs υ hυ A hc) h.2⟩

theorem BC.Ty.closed_openBody {βs : List Lifetime} {n : Nat} (hβ : βs.length = n)
    {τ : BC.Ty} (h : τ.ClosedIn [n]) : (τ.open (βs.map some)).ClosedIn [] :=
  BC.Ty.closedIn_openLft hβ τ [] h

/-! ### Frozen lifetimes under an opened binder -/

/-- `Γ` with the lifetimes `β⃗` added as live and frozen (the constraints are
    dropped: only the frozen set matters below). Proof-only. -/
def BC.LftCtx.freezeWith (Γ : BC.LftCtx) (βs : List Lifetime) : BC.LftCtx where
  live := Γ.live ∪ βs.toFinset
  frozen := Γ.frozen ∪ βs.toFinset
  constraints := ∅
  frozenLive := Finset.union_subset_union Γ.frozenLive (Finset.Subset.refl _)
  liveValid := by simp

theorem BC.LftVar.freeLifetimes_bind_openLft {βs : List Lifetime} {k : Nat}
    {a : Option BC.LftVar} {α : Lifetime}
    (h : α ∈ BC.LftVar.freeLifetimes (a.bind (BC.LftVar.open (βs.map some) k))) :
    α ∈ BC.LftVar.freeLifetimes a ∨ α ∈ βs := by
  rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at h
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp at h
  · left
    simpa [BorrowCheck.BC.LftVar.open] using h.symm
  · right
    simp only [Option.bind_some, BorrowCheck.BC.LftVar.open] at h
    split at h
    · rcases hβ : (βs.map some)[i]? with _ | β
      · rw [hβ] at h; simp at h
      · rw [hβ] at h
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hβ
        obtain ⟨γ, hγ, rfl⟩ := hβ
        simp only [BorrowCheck.BC.LftVar.ofOpt, Option.map_some, Option.some.injEq,
          BorrowCheck.BC.LftVar.free.injEq] at h
        subst h
        exact List.mem_of_getElem? hγ
    · simp at h

theorem BC.LftVarConstraint.lifetimes_openLft {βs : List Lifetime} {k : Nat}
    {C : List BC.LftVarConstraint} {α : Lifetime}
    (h : α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.open (βs.map some) k C)) :
    α ∈ BC.LftVarConstraint.lifetimes C ∨ α ∈ βs := by
  obtain ⟨c, hc, hα⟩ := BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mp h
  simp only [BorrowCheck.BC.LftVarConstraint.open, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  rcases hα with hα | hα
  · rcases BC.LftVar.freeLifetimes_bind_openLft hα with hα | hα
    · exact Or.inl (BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hα⟩)
    · exact Or.inr hα
  · rcases BC.LftVar.freeLifetimes_bind_openLft hα with hα | hα
    · exact Or.inl (BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hα⟩)
    · exact Or.inr hα

/-! ### Closing a binder -/

theorem BC.LftVar.freeLifetimes_map_closeLft {βs : List Lifetime} {k : Nat}
    {a : Option BC.LftVar} {α : Lifetime}
    (h : α ∈ BC.LftVar.freeLifetimes (a.map (BC.LftVar.close βs k))) :
    α ∈ BC.LftVar.freeLifetimes a ∧ α ∉ βs := by
  rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at h ⊢
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp at h
  · simp only [Option.map_some, BorrowCheck.BC.LftVar.close, Option.some.injEq] at h
    split at h
    · cases h
    · rename_i hidx
      cases h
      exact ⟨rfl, fun hm => by simp [List.idxOf?_eq_none_iff.mp hidx] at hm⟩
  · simp [BorrowCheck.BC.LftVar.close] at h

theorem BC.LftVarConstraint.lifetimes_closeLft {βs : List Lifetime} {k : Nat}
    {C : List BC.LftVarConstraint} {α : Lifetime}
    (h : α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.close βs k C)) :
    α ∈ BC.LftVarConstraint.lifetimes C ∧ α ∉ βs := by
  obtain ⟨c, hc, hα⟩ := BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mp h
  simp only [BorrowCheck.BC.LftVarConstraint.close, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  rcases hα with hα | hα
  · obtain ⟨hα, hn⟩ := BC.LftVar.freeLifetimes_map_closeLft hα
    exact ⟨BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hα⟩, hn⟩
  · obtain ⟨hα, hn⟩ := BC.LftVar.freeLifetimes_map_closeLft hα
    exact ⟨BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hα⟩, hn⟩

/-! ### Re-opening a closed binder at other lifetimes

`open(δ⃗, close(β⃗, τ))` renames `β⃗` into `δ⃗` on the non-layout positions of a
valid type. -/

/-- `close(β⃗)` then `open(δ⃗)` at the binder `k`, on an optional lifetime. -/
def BC.LftVar.closeOpen (k : Nat) (βs δs : List Lifetime) (x : Option BC.LftVar) :
    Option BC.LftVar :=
  (x.map (BC.LftVar.close βs k)).bind (BC.LftVar.open (δs.map some) k)

theorem BC.LftVar.openLft_closeOpen_comm {j k : Nat} (hjk : j ≠ k)
    {βs δs γs : List Lifetime} (hdisj : ∀ γ ∈ γs, γ ∉ βs) (x : Option BC.LftVar) :
    (BC.LftVar.closeOpen k βs δs x).bind (BC.LftVar.open (γs.map some) j) =
      BC.LftVar.closeOpen k βs δs (x.bind (BC.LftVar.open (γs.map some) j)) := by
  have hkj : k ≠ j := Ne.symm hjk
  rcases x with _ | ⟨a⟩ | ⟨d, i⟩
  · rfl
  · rcases hidx : βs.idxOf? a with _ | i
    · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close, hidx,
        BorrowCheck.BC.LftVar.open]
    · rcases hδ : δs[i]? with _ | δ
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close, hidx,
          BorrowCheck.BC.LftVar.open, hδ, hkj]
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close, hidx,
          BorrowCheck.BC.LftVar.open, hδ, BorrowCheck.BC.LftVar.ofOpt]
  · by_cases hdk : d = k
    · subst hdk
      rcases hδ : δs[i]? with _ | δ
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close,
          BorrowCheck.BC.LftVar.open, hδ, hkj]
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close,
          BorrowCheck.BC.LftVar.open, hδ, hkj, BorrowCheck.BC.LftVar.ofOpt]
    · by_cases hdj : d = j
      · subst hdj
        rcases hγ : γs[i]? with _ | γ
        · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close,
            BorrowCheck.BC.LftVar.open, hγ, hdk]
        · have hγβ : γ ∉ βs := hdisj γ (List.mem_of_getElem? hγ)
          simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close,
            BorrowCheck.BC.LftVar.open, hγ, hdk, BorrowCheck.BC.LftVar.ofOpt,
            List.idxOf?_eq_none_iff.mpr hγβ]
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close,
          BorrowCheck.BC.LftVar.open, hdk, hdj]

/-- `close(β⃗)` then `open(δ⃗)` at the binder `k`, on a type. -/
def BC.Ty.closeOpen (k : Nat) (βs δs : List Lifetime) (τ : BC.Ty) : BC.Ty :=
  (τ.close βs k).open (δs.map some) k

theorem BC.LftVarConstraint.openLft_closeOpen_comm {j k : Nat} (hjk : j ≠ k)
    {βs δs γs : List Lifetime} (hdisj : ∀ γ ∈ γs, γ ∉ βs) (C : List BC.LftVarConstraint) :
    BC.LftVarConstraint.open (γs.map some) j
        (BC.LftVarConstraint.open (δs.map some) k (BC.LftVarConstraint.close βs k C)) =
      BC.LftVarConstraint.open (δs.map some) k (BC.LftVarConstraint.close βs k
        (BC.LftVarConstraint.open (γs.map some) j C)) := by
  simp only [BorrowCheck.BC.LftVarConstraint.open, BorrowCheck.BC.LftVarConstraint.close,
    List.map_map]
  refine List.map_congr_left fun c _ => ?_
  have h1 := BC.LftVar.openLft_closeOpen_comm hjk (δs := δs) hdisj c.shorter
  have h2 := BC.LftVar.openLft_closeOpen_comm hjk (δs := δs) hdisj c.longer
  simp only [BC.LftVar.closeOpen] at h1 h2
  simp only [Function.comp_apply, h1, h2]

/-- Opening another binder commutes with re-opening a closed binder. -/
theorem BC.Ty.openLft_closeOpen_comm {βs δs γs : List Lifetime}
    (hdisj : ∀ γ ∈ γs, γ ∉ βs) (τ : BC.Ty) :
    ∀ (j k : Nat), j ≠ k →
      (BC.Ty.closeOpen k βs δs τ).open (γs.map some) j =
        BC.Ty.closeOpen k βs δs (τ.open (γs.map some) j) := by
  have hv := fun {j k : Nat} (h : j ≠ k) (x : Option BC.LftVar) =>
    BC.LftVar.openLft_closeOpen_comm h (δs := δs) hdisj x
  simp only [BC.LftVar.closeOpen] at hv
  simp only [BC.Ty.closeOpen]
  apply BorrowCheck.BC.Ty.rec
    (motive_1 := fun τ => ∀ (j k : Nat), j ≠ k →
      ((τ.close βs k).open (δs.map some) k).open (γs.map some) j =
        ((τ.open (γs.map some) j).close βs k).open (δs.map some) k)
    (motive_2 := fun τs => ∀ (j k : Nat), j ≠ k →
      ((τs.map (BC.Ty.close βs k)).map (BC.Ty.open (δs.map some) k)).map
          (BC.Ty.open (γs.map some) j) =
        ((τs.map (BC.Ty.open (γs.map some) j)).map (BC.Ty.close βs k)).map
          (BC.Ty.open (δs.map some) k))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (j k : Nat), j ≠ k →
      ((υs.map (BC.Ty.close βs k)).map (BC.Ty.open (δs.map some) k)).map
          (BC.Ty.open (γs.map some) j) =
        ((υs.map (BC.Ty.open (γs.map some) j)).map (BC.Ty.close βs k)).map
          (BC.Ty.open (δs.map some) k))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (j k : Nat), j ≠ k →
      ((υs.map (BC.Ty.close βs k)).map (BC.Ty.open (δs.map some) k)).map
          (BC.Ty.open (γs.map some) j) =
        ((υs.map (BC.Ty.open (γs.map some) j)).map (BC.Ty.close βs k)).map
          (BC.Ty.open (δs.map some) k))
    (t := τ)
  case lit | var | symbolic =>
    intros; simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close]
  case tuple =>
    intro τs ih j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ih j k h]
  case mutBorrow =>
    intro α p q ihp ihq j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ihp j k h,
      ihq j k h, hv h]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ih j k h, hv h]
  case resBorrow =>
    intro α p β fr ihp ihf j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ihp j k h,
      ihf j k h, hv h]
  case resLoan =>
    intro α p q β fr ihp ihq ihf j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ihp j k h,
      ihq j k h, ihf j k h, hv h]
  case box | bot =>
    intro v ih j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ih j k h]
  case adt =>
    intro T αs vs ih j k h
    have ih' := ih j k h
    simp only [List.map_map] at ih'
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, List.map_map, ih']
    refine congrArg₂ _ (List.map_congr_left fun a _ => ?_) rfl
    simp only [Function.comp_apply, hv h]
  case cons =>
    intro T n vs ws ihv ihw j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ihv j k h,
      ihw j k h]
  case fnPtr =>
    intro n C vs v ihs ih j k h
    have h' : j + 1 ≠ k + 1 := by omega
    have hC := BC.LftVarConstraint.openLft_closeOpen_comm h' (δs := δs) hdisj C
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ihs _ _ h',
      ih _ _ h', hC]
  case ifThenElse =>
    intro s v w ihv ihw j k h
    simp only [BorrowCheck.BC.Ty.open, BorrowCheck.BC.Ty.close, ihv j k h,
      ihw j k h]
  case variants =>
    intro T τs V ihτ ihV j k h
    simp only [BorrowCheck.BC.Ty.open_variants, BorrowCheck.BC.Ty.close_variants, ihτ j k h,
      BorrowCheck.BC.Variants.map_optMap_map]
    congr 1
    apply BorrowCheck.BC.Variants.map_optMap_congr
    intro υs hυs
    have := ihV υs hυs j k h
    simp only [List.map_map] at this
    exact this
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs j k h
    simp only [List.map_cons, ih j k h, ihs j k h]
  case nil => exact BorrowCheck.BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BorrowCheck.BC.Variants.forall_cons h₀ h
  case none => exact BorrowCheck.BC.OptTys.forall_none
  case some => intro υs h; exact BorrowCheck.BC.OptTys.forall_some h

theorem BC.LftVar.closeOpen_ofOpt {βs δs : List Lifetime}
    (hlen : βs.length = δs.length) (k : Nat) (a : Option Lifetime) :
    BC.LftVar.closeOpen k βs δs (BC.LftVar.ofOpt a) =
      BC.LftVar.ofOpt (a.map (BC.Lifetime.listMap βs δs)) := by
  rcases a with _ | a
  · rfl
  · rcases hidx : βs.idxOf? a with _ | i
    · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close, hidx,
        BorrowCheck.BC.LftVar.open, BC.Lifetime.listMap, BorrowCheck.BC.LftVar.ofOpt]
    · have hi : i < δs.length := by
        rw [← hlen]; exact List.idxOf?_eq_some_iff.mp hidx |>.1 |> fun h => by
          simpa using h
      simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.close, hidx,
        BorrowCheck.BC.LftVar.open, List.getElem?_eq_getElem hi, BC.Lifetime.listMap,
        List.getD_eq_getElem?_getD, BorrowCheck.BC.LftVar.ofOpt]

theorem BC.LftVarConstraint.AllValid.closeOpen {Γ₁ Γ₂ : BC.LftCtx} {βs δs : List Lifetime}
    (hlen : βs.length = δs.length)
    (hmap : ∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α))
    (k : Nat) {C : List BC.LftVarConstraint} (h : BC.LftVarConstraint.AllValid Γ₁ C) :
    BC.LftVarConstraint.AllValid Γ₂
      (BC.LftVarConstraint.open (δs.map some) k (BC.LftVarConstraint.close βs k C)) := by
  have hopt : ∀ a : Option Lifetime, BC.LftValid Γ₁ a →
      BC.LftValid Γ₂ (a.map (BC.Lifetime.listMap βs δs)) := by
    intro a ha
    rcases a with _ | a
    · exact BorrowCheck.BC.LftValid_none
    · exact BorrowCheck.BC.LftValid_some.mpr (hmap a (BorrowCheck.BC.LftValid_some.mp ha))
  intro c hc
  simp only [BorrowCheck.BC.LftVarConstraint.open, BorrowCheck.BC.LftVarConstraint.close,
    List.map_map, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  obtain ⟨α, β, rfl, hα, hβ⟩ := h c₀ hc₀
  refine ⟨α.map (BC.Lifetime.listMap βs δs), β.map (BC.Lifetime.listMap βs δs), ?_,
    hopt α hα, hopt β hβ⟩
  have h₁ := BC.LftVar.closeOpen_ofOpt hlen k α
  have h₂ := BC.LftVar.closeOpen_ofOpt hlen k β
  simp only [BC.LftVar.closeOpen] at h₁ h₂
  simp only [Function.comp_apply, BorrowCheck.BC.LftVar.monadLift_eq_ofOpt, h₁, h₂]

/-- `∀ α? ∈ close(βs, τ), Q(α?)` from `∀ α? ∈ τ, P(α?)`, when closing sends the
    lifetimes satisfying `P` to lifetimes satisfying `Q` at every depth. -/
theorem BC.Ty.allLifetimes_closeLft {P Q : Option BC.LftVar → Prop} {βs : List Lifetime}
    (hPQ : ∀ k α, P α → Q (α.map (BC.LftVar.close βs k))) :
    ∀ τ : BC.Ty, τ.allLifetimes P → ∀ k, (τ.close βs k).allLifetimes Q := by
  intro τ
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit => simp [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
  | var => simp [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact fun ⟨hα, hp, hc⟩ k => ⟨hPQ k α hα, ihp hp k, ihc hc k⟩
  | mutLoan α τ ih =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact fun ⟨hα, h⟩ k => ⟨hPQ k α hα, ih h k⟩
  | shrBorrow α τ ih =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact fun ⟨hα, h⟩ k => ⟨hPQ k α hα, ih h k⟩
  | shrLoan α τ ih =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact fun ⟨hα, h⟩ k => ⟨hPQ k α hα, ih h k⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact fun ⟨hα, hp, hβ, hf⟩ k => ⟨hPQ k α hα, ihp hp k, hPQ k β hβ, ihf hf k⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact fun ⟨hα, hp, hc, hβ, hf⟩ k =>
        ⟨hPQ k α hα, ihp hp k, ihc hc k, hPQ k β hβ, ihf hf k⟩
  | box τ ih =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes,
        List.forall_mem_map]
      exact fun h k τ hτ => ih τ hτ (h τ hτ) k
  | adt T αs τs ih =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes,
        List.forall_mem_map]
      exact fun ⟨hαs, hτs⟩ k =>
        ⟨fun α' hα' => hPQ k α' (hαs α' hα'), fun τ hτ => ih τ hτ (hτs τ hτ) k⟩
  | cons T n τs υs _ ihυ =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes,
        List.forall_mem_map]
      exact fun h k υ hυ => ihυ υ hυ (h υ hυ) k
  | bot => simp [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes,
        BorrowCheck.BC.LftVarConstraint.close, List.forall_mem_map]
      exact fun ⟨hC, hτs, hτ⟩ k =>
        ⟨fun c hc => ⟨hPQ (k + 1) _ (hC c hc).1, hPQ (k + 1) _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ') (k + 1), ih hτ (k + 1)⟩
  | symbolic => simp [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BorrowCheck.BC.Ty.close, BorrowCheck.BC.Ty.allLifetimes]
      exact fun ⟨h₀, h₁⟩ k => ⟨ih₀ h₀ k, ih₁ h₁ k⟩
  | variants T τs V _ ihV =>
      intro h k
      rw [BorrowCheck.BC.Ty.close_variants]
      simp only [BorrowCheck.BC.Ty.allLifetimes] at h ⊢
      exact BorrowCheck.BC.Variants.forall_map_optMap_of
        (fun υs hυs υ hυ hυ' => ihV υs hυs υ hυ hυ' k) h

/-- Re-opening a closed binder at other lifetimes preserves validity, along the
    induced lifetime map, when the new opening lifetimes are live. -/
theorem BC.Ty.ValidLifetimes.closeOpen {βs δs : List Lifetime} :
    ∀ (τ : BC.Ty) (k : Nat) {Γ₁ Γ₂ : BC.LftCtx},
      (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α)) →
      (∀ δ ∈ δs, BC.LftLive Γ₂ δ) →
      τ.ValidLifetimes Γ₁ → (BC.Ty.closeOpen k βs δs τ).ValidLifetimes Γ₂ := by
  intro τ k Γ₁ Γ₂ hmap hδ h
  have hclose : (τ.close βs k).ValidLifetimes Γ₂ := by
    refine BC.Ty.allLifetimes_closeLft (fun j α hα => ?_) τ h k
    rcases α with _ | (a | b)
    · exact BorrowCheck.BC.LftValidV_none
    · simp only [Option.map_some, BorrowCheck.BC.LftVar.close]
      cases hi : βs.idxOf? a with
      | some i => trivial
      | none =>
          have ha := hmap a (BorrowCheck.BC.LftValidV_free.mp hα)
          rw [BC.Lifetime.listMap_of_not_mem (List.idxOf?_eq_none_iff.mp hi)] at ha
          exact BorrowCheck.BC.LftValidV_free.mpr ha
    · trivial
  refine BorrowCheck.BC.Ty.allLifetimes_openLft (fun _ hα => hα) (fun β hβ => ?_) _ hclose k
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  exact BorrowCheck.BC.LftValidV_free.mpr (hδ b hb)

end BorrowCheck.LLBCA

end
