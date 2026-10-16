module

public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.LLBCA.Frozen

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
    BorrowCheck.BC.LftCtx.killSet]

theorem BC.LftLive.addLives_iff {Γ : BC.LftCtx} {βs : List Lifetime} {α : Lifetime} :
    BC.LftLive (Γ.addLives βs) α ↔ BC.LftLive Γ α ∨ α ∈ βs := by
  simp only [BorrowCheck.BC.LftLive, BC.LftCtx.live_addLives, Finset.mem_union,
    List.mem_toFinset]

/-- Validity is preserved along a lifetime renaming sending live lifetimes to
    live lifetimes. -/
theorem BC.Value.AllValidLifetimes.rename {Γ Γ' : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α)) {τ : BC.Value}
    (h : τ.AllValidLifetimes Γ) : (τ.substLifetimes σ).AllValidLifetimes Γ' := by
  rw [BorrowCheck.BC.Value.substLifetimes_eq_mapOpt]
  refine BorrowCheck.BC.Value.AllValidLifetimes.mapOpt (fun a ha => ?_) τ h
  cases a with
  | none => trivial
  | some a => exact hlive a ha

theorem BC.LftVarConstraint.AllValid.rename {Γ Γ' : BC.LftCtx}
    {σ : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α)) {C : List BC.LftVarConstraint}
    (h : BC.LftVarConstraint.AllValid Γ C) :
    BC.LftVarConstraint.AllValid Γ' (BC.LftVarConstraint.substLifetimes σ C) := by
  have hopt : ∀ a : Option BC.LftVar, BC.LftLiveOpt Γ a →
      BC.LftLiveOpt Γ' (a.map (BC.LftVar.rename σ)) := by
    intro a ha
    rcases a with _ | (a | b)
    · trivial
    · exact hlive a ha
    · exact ha.elim
  intro c hc
  simp only [BorrowCheck.BC.LftVarConstraint.substLifetimes, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨hopt _ (h c₀ hc₀).1, hopt _ (h c₀ hc₀).2⟩

/-- The body conditions of `Γ ⊢ valid(fn_ptr)` at given opening lifetimes. -/
def BC.FnPtrValidAt (Γ : BC.LftCtx) (C : List BC.LftVarConstraint) (τs : List BC.Value)
    (τ : BC.Value) (βs : List Lifetime) : Prop :=
  BC.LftVarConstraint.AllValid (Γ.addLives βs)
      (BC.LftVarConstraint.openBody (βs.map some) C) ∧
    BC.Values.AllValidLifetimes (Γ.addLives βs) (τs.map (·.openBody (βs.map some))) ∧
    (τ.openBody (βs.map some)).AllValidLifetimes (Γ.addLives βs)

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

/-- `Γ ⊢ valid(fn_ptr)` holds at *every* choice of opening lifetimes: the
    opened body only mentions the lifetimes of the type, which are live, and the
    opening lifetimes, which are made live. -/
theorem BC.Value.AllValidLifetimes.fnPtr_at {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value}
    (h : (BC.Value.fnPtr n C τs τ).AllValidLifetimes Γ) {βs : List Lifetime}
    (hlen : βs.length = n) : BC.FnPtrValidAt Γ C τs τ βs := by
  rw [BorrowCheck.BC.Value.AllValidLifetimes] at h
  obtain ⟨γs, ⟨hγlen, hγnd, hγfresh⟩, hC, hτs, hτ⟩ := h
  let ρ := BC.Lifetime.listMap γs βs
  have hγout : ∀ x ∈ Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes, x ∉ γs := by
    intro x hx hxγ
    have : x ∈ γs.toFinset ∩ (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxγ, hx⟩
    rw [hγfresh] at this
    exact Finset.notMem_empty x this
  have hfix : ∀ x ∈ Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes, ρ x = x :=
    fun x hx => BC.Lifetime.listMap_of_not_mem (hγout x hx)
  have hmap : γs.map ρ = βs := BC.Lifetime.map_listMap hγnd (by rw [hγlen, hlen])
  have hlive : ∀ α, BC.LftLive (Γ.addLives γs) α → BC.LftLive (Γ.addLives βs) (ρ α) := by
    intro α hα
    rcases BC.LftLive.addLives_iff.mp hα with hα | hα
    · have hmem : α ∈ Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes :=
        Finset.mem_union_left _ (by
          simp only [BorrowCheck.BC.LftCtx.lifetimes, Finset.mem_union]
          exact Or.inl (Or.inl hα))
      rw [hfix α hmem]
      exact BC.LftLive.addLives_iff.mpr (Or.inl hα)
    · refine BC.LftLive.addLives_iff.mpr (Or.inr ?_)
      rw [← hmap]
      exact List.mem_map_of_mem hα
  have hτfix : ∀ σ ∈ τ :: τs, ∀ x ∈ σ.allLifetimes, ρ x = x := by
    intro σ hσ x hx
    refine hfix x (Finset.mem_union_right _ ?_)
    simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union]
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact Or.inr hx
    · exact Or.inl (Or.inr (BorrowCheck.BC.Values.mem_foldl_allLifetimes hσ hx))
  have hCfix : BC.LftVarConstraint.substLifetimes ρ C = C := by
    apply BorrowCheck.BC.LftVarConstraint.substLifetimes_eq_self
    intro x hx
    refine hfix x (Finset.mem_union_right _ ?_)
    simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hx)
  refine ⟨?_, ?_, ?_⟩
  · have := BC.LftVarConstraint.AllValid.rename hlive hC
    rwa [BorrowCheck.BC.LftVarConstraint.substLifetimes_openBody, hCfix, hmap] at this
  · rw [BorrowCheck.BC.Values.allValid_iff] at hτs ⊢
    intro σ' hσ'
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
    have := BC.Value.AllValidLifetimes.rename hlive (hτs _ (List.mem_map_of_mem hσ))
    rwa [BorrowCheck.BC.Value.substLifetimes_openBody, hmap,
      BorrowCheck.BC.Value.substLifetimes_eq_self (hτfix σ (List.mem_cons_of_mem _ hσ))]
      at this
  · have := BC.Value.AllValidLifetimes.rename hlive hτ
    rwa [BorrowCheck.BC.Value.substLifetimes_openBody, hmap,
      BorrowCheck.BC.Value.substLifetimes_eq_self (hτfix τ List.mem_cons_self)] at this

/-- Introduction of `Γ ⊢ valid(fn_ptr)` at some fresh opening lifetimes. -/
theorem BC.Value.AllValidLifetimes.fnPtr_intro {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value} {βs : List Lifetime}
    (hβ : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes))
    (h : BC.FnPtrValidAt Γ C τs τ βs) :
    (BC.Value.fnPtr n C τs τ).AllValidLifetimes Γ := by
  rw [BorrowCheck.BC.Value.AllValidLifetimes]
  exact ⟨βs, hβ, h⟩

/-- Renaming the free lifetimes preserves the closedness of a type. -/
theorem BC.Value.ClosedIn.substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (τ : BC.Value) {A : List Nat}, τ.ClosedIn A → (τ.substLifetimes σ).ClosedIn A := by
  have hl : ∀ {A : List Nat} {τs : List BC.Value},
      (∀ τ ∈ τs, ∀ {A : List Nat}, τ.ClosedIn A → (τ.substLifetimes σ).ClosedIn A) →
      BC.Values.ClosedIn A τs → BC.Values.ClosedIn A (τs.map (BC.Value.substLifetimes σ)) := by
    intro A τs ih h
    rw [BorrowCheck.BC.Values.LC_iff] at h ⊢
    intro υ hυ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hυ
    exact ih τ hτ (h τ hτ)
  have hv : ∀ {A : List Nat} {α : Option BC.LftVar}, BC.LftVar.ClosedIn A α →
      BC.LftVar.ClosedIn A (α.map (BC.LftVar.rename σ)) :=
    fun h => BorrowCheck.BC.LftVar.closedIn_map_rename.mpr h
  intro τ
  induction τ using BorrowCheck.BC.Value.induct with
  | lit => intro A h; simpa only [BorrowCheck.BC.Value.substLifetimes] using h
  | var => intro A h; simpa only [BorrowCheck.BC.Value.substLifetimes] using h
  | symbolic => intro A h; simpa only [BorrowCheck.BC.Value.substLifetimes] using h
  | tuple τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact hl ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp h.2.1, ihc h.2.2.1, hv h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp h.2.1, hv h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ih h
  | bot τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      refine ⟨fun α hα => ?_, hl ih h.2⟩
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact hv (h.1 β hβ)
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hl ihτ h.1, hl ihυ h.2⟩
  | fnPtr n C τs τ ihs ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      refine ⟨fun c hc => ?_, hl ihs h.2.1, ih h.2.2⟩
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ⟨hv (h.1 c₀ hc₀).1, hv (h.1 c₀ hc₀).2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [BorrowCheck.BC.Value.substLifetimes, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

private theorem foldl_typeVars_map {f : BC.Value → BC.Value} :
    ∀ (τs : List BC.Value) (acc : Finset String), (∀ τ ∈ τs, (f τ).typeVars = τ.typeVars) →
      (τs.map f).foldl (fun acc τ => acc ∪ τ.typeVars) acc =
        τs.foldl (fun acc τ => acc ∪ τ.typeVars) acc
  | [], _, _ => rfl
  | τ :: τs, acc, h => by
      simp only [List.map_cons, List.foldl_cons, h τ List.mem_cons_self]
      exact foldl_typeVars_map τs _ (fun σ hσ => h σ (List.mem_cons_of_mem _ hσ))

/-- Opening a binder does not change the type variables. -/
theorem BC.Value.typeVars_openLft (βs : List (Option Lifetime)) :
    ∀ (τ : BC.Value) (k : Nat), (τ.openLft k βs).typeVars = τ.typeVars := by
  intro τ
  induction τ using BorrowCheck.BC.Value.induct with
  | lit => intro k; simp only [BorrowCheck.BC.Value.openLft]
  | var => intro k; simp only [BorrowCheck.BC.Value.openLft]
  | symbolic => intro k; simp only [BorrowCheck.BC.Value.openLft]
  | tuple τs ih =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars]
      exact foldl_typeVars_map τs ∅ (fun τ hτ => ih τ hτ k)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ihp k, ihc k]
  | shrBorrow α τ ih =>
      intro k; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ih k]
  | mutLoan α τ ih =>
      intro k; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ih k]
  | shrLoan α τ ih =>
      intro k; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ih k]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ihp k, ihc k,
        ihf k]
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ihp k, ihf k]
  | box τ ih =>
      intro k; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ih k]
  | bot τ ih =>
      intro k; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars]
      exact foldl_typeVars_map τs ∅ (fun τ hτ => ih τ hτ k)
  | cons T n τs υs ihτ ihυ =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars]
      rw [foldl_typeVars_map τs ∅ (fun τ hτ => ihτ τ hτ k),
        foldl_typeVars_map υs ∅ (fun υ hυ => ihυ υ hυ k)]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ih (k + 1)]
      rw [foldl_typeVars_map τs ∅ (fun τ hτ => ihs τ hτ (k + 1))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.typeVars, ih₀ k, ih₁ k]

theorem BC.Value.typeVars_openBody (βs : List (Option Lifetime)) (τ : BC.Value) :
    (τ.openBody βs).typeVars = τ.typeVars :=
  BC.Value.typeVars_openLft βs τ 0

private theorem BC.LftLiveOpt.of_both {Γ₁ Γ₂ Γ₃ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ α → BC.LftLive Γ₃ α)
    {α : Option BC.LftVar} (h₁ : BC.LftLiveOpt Γ₁ α) (h₂ : BC.LftLiveOpt Γ₂ α) :
    BC.LftLiveOpt Γ₃ α := by
  rcases α with _ | (a | b)
  · trivial
  · exact hmap a h₁ h₂
  · exact h₁.elim

/-- Validity in two contexts gives validity in any context making live the
    lifetimes live in both (e.g. their intersection, or a larger context). -/
theorem BC.Value.AllValidLifetimes.of_both :
    ∀ (τ : BC.Value) {Γ₁ Γ₂ Γ₃ : BC.LftCtx},
      (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ α → BC.LftLive Γ₃ α) →
      τ.AllValidLifetimes Γ₁ → τ.AllValidLifetimes Γ₂ → τ.AllValidLifetimes Γ₃ := by
  have hlist : ∀ {τs : List BC.Value},
      (∀ τ ∈ τs, ∀ {Γ₁ Γ₂ Γ₃ : BC.LftCtx},
        (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ α → BC.LftLive Γ₃ α) →
        τ.AllValidLifetimes Γ₁ → τ.AllValidLifetimes Γ₂ → τ.AllValidLifetimes Γ₃) →
      ∀ {Γ₁ Γ₂ Γ₃ : BC.LftCtx},
        (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ α → BC.LftLive Γ₃ α) →
        BC.Values.AllValidLifetimes Γ₁ τs → BC.Values.AllValidLifetimes Γ₂ τs →
          BC.Values.AllValidLifetimes Γ₃ τs := by
    intro τs ih Γ₁ Γ₂ Γ₃ hmap h₁ h₂
    rw [BorrowCheck.BC.Values.allValid_iff] at h₁ h₂ ⊢
    exact fun τ hτ => ih τ hτ hmap (h₁ τ hτ) (h₂ τ hτ)
  intro τ
  induction τ using BorrowCheck.BC.Value.induct_open with
  | lit => intros; rw [BorrowCheck.BC.Value.AllValidLifetimes]; trivial
  | var => intros; rw [BorrowCheck.BC.Value.AllValidLifetimes]; trivial
  | symbolic => intros; rw [BorrowCheck.BC.Value.AllValidLifetimes]; trivial
  | bot => intros; rw [BorrowCheck.BC.Value.AllValidLifetimes]; trivial
  | tuple τs ih =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact hlist ih hmap h₁ h₂
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨BC.LftLiveOpt.of_both hmap h₁.1 h₂.1, ihp hmap h₁.2.1 h₂.2.1,
        ihc hmap h₁.2.2 h₂.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨BC.LftLiveOpt.of_both hmap h₁.1 h₂.1, ih hmap h₁.2 h₂.2⟩
  | mutLoan α τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨BC.LftLiveOpt.of_both hmap h₁.1 h₂.1, ih hmap h₁.2 h₂.2⟩
  | shrLoan α τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨BC.LftLiveOpt.of_both hmap h₁.1 h₂.1, ih hmap h₁.2 h₂.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨BC.LftLiveOpt.of_both hmap h₁.1 h₂.1, BC.LftLiveOpt.of_both hmap h₁.2.1 h₂.2.1,
        ihp hmap h₁.2.2.1 h₂.2.2.1, ihc hmap h₁.2.2.2.1 h₂.2.2.2.1,
        ihf hmap h₁.2.2.2.2 h₂.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨BC.LftLiveOpt.of_both hmap h₁.1 h₂.1, BC.LftLiveOpt.of_both hmap h₁.2.1 h₂.2.1,
        ihp hmap h₁.2.2.1 h₂.2.2.1, ihf hmap h₁.2.2.2 h₂.2.2.2⟩
  | box τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ih hmap h₁ h₂
  | adt T αs τs ih =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨fun α hα => BC.LftLiveOpt.of_both hmap (h₁.1 α hα) (h₂.1 α hα),
        hlist ih hmap h₁.2 h₂.2⟩
  | cons T n τs υs ihτ ihυ =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact hlist ihυ hmap h₁ h₂
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h₁ h₂ ⊢
      exact ⟨ih₀ hmap h₁.1 h₂.1, ih₁ hmap h₁.2 h₂.2⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ₁ Γ₂ Γ₃ hmap h₁ h₂
      obtain ⟨βs, hβlen, hβnd, hβout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (Γ₃.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) n
      have hβ : BC.Fresh n βs (Γ₃.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) :=
        ⟨hβlen, hβnd, Finset.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨hxβ, hxX⟩ := Finset.mem_inter.mp hx
          exact hβout x (List.mem_toFinset.mp hxβ) hxX⟩
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := BC.Value.AllValidLifetimes.fnPtr_at h₁ hβlen
      obtain ⟨hC₂, hτs₂, hτ₂⟩ := BC.Value.AllValidLifetimes.fnPtr_at h₂ hβlen
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hmap' : ∀ α, BC.LftLive (Γ₁.addLives βs) α → BC.LftLive (Γ₂.addLives βs) α →
          BC.LftLive (Γ₃.addLives βs) α := by
        intro α ha₁ ha₂
        rcases BC.LftLive.addLives_iff.mp ha₁ with ha₁ | ha₁
        · rcases BC.LftLive.addLives_iff.mp ha₂ with ha₂ | ha₂
          · exact BC.LftLive.addLives_iff.mpr (Or.inl (hmap α ha₁ ha₂))
          · exact BC.LftLive.addLives_iff.mpr (Or.inr ha₂)
        · exact BC.LftLive.addLives_iff.mpr (Or.inr ha₁)
      refine BC.Value.AllValidLifetimes.fnPtr_intro hβ ⟨?_, ?_, ihτ hmap' hτ₁ hτ₂⟩
      · intro c hc
        exact ⟨BC.LftLiveOpt.of_both hmap' (hC₁ c hc).1 (hC₂ c hc).1,
          BC.LftLiveOpt.of_both hmap' (hC₁ c hc).2 (hC₂ c hc).2⟩
      · rw [BorrowCheck.BC.Values.allValid_iff] at hτs₁ hτs₂ ⊢
        intro σ' hσ'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
        exact ihτs σ hσ hmap' (hτs₁ _ hσ') (hτs₂ _ hσ')

/-! ### Opening preserves closedness -/

theorem BC.LftVar.closedIn_openLft {A : List Nat} {βs : List Lifetime} {n : Nat}
    (hβ : βs.length = n) {a : Option BC.LftVar} (h : BC.LftVar.ClosedIn (A ++ [n]) a) :
    BC.LftVar.ClosedIn A (a.bind (BC.LftVar.openLft A.length (βs.map some))) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [Option.bind_some, BorrowCheck.BC.LftVar.openLft]
    simp only [BorrowCheck.BC.LftVar.ClosedIn] at h
    by_cases hd : d = A.length
    · subst hd
      rw [List.getElem?_append_right le_rfl] at h
      simp only [Nat.sub_self, List.getElem?_cons_zero] at h
      simp only [if_true, List.getElem?_map, List.getElem?_eq_getElem (hβ ▸ h),
        Option.map_some, BorrowCheck.BC.LftVar.ofOpt]
      trivial
    · rw [if_neg hd]
      simp only [BorrowCheck.BC.LftVar.ClosedIn]
      rcases Nat.lt_or_gt_of_ne hd with hd | hd
      · rwa [List.getElem?_append_left hd] at h
      · rw [List.getElem?_eq_none (by simp; omega)] at h
        exact h.elim

/-- Opening the outermost binder (at depth `A.length`) of a type closed under
    `A ++ [n]` with `n` free lifetimes gives a type closed under `A`. -/
theorem BC.Value.closedIn_openLft {βs : List Lifetime} {n : Nat} (hβ : βs.length = n) :
    ∀ (τ : BC.Value) (A : List Nat), τ.ClosedIn (A ++ [n]) →
      (τ.openLft A.length (βs.map some)).ClosedIn A := by
  have hl : ∀ {τs : List BC.Value} {A : List Nat},
      (∀ τ ∈ τs, ∀ (A : List Nat), τ.ClosedIn (A ++ [n]) →
        (τ.openLft A.length (βs.map some)).ClosedIn A) →
      BC.Values.ClosedIn (A ++ [n]) τs →
      BC.Values.ClosedIn A (τs.map (BC.Value.openLft A.length (βs.map some))) := by
    intro τs A ih h
    rw [BorrowCheck.BC.Values.LC_iff] at h ⊢
    intro υ hυ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hυ
    exact ih τ hτ A (h τ hτ)
  have hv := fun {A : List Nat} {a : Option BC.LftVar} (h : BC.LftVar.ClosedIn (A ++ [n]) a) =>
    BC.LftVar.closedIn_openLft (A := A) hβ h
  intro τ
  induction τ using BorrowCheck.BC.Value.induct with
  | lit => intro A _; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn]
  | var => intro A _; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn]
  | symbolic => intro A _; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn]
  | tuple τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact hl ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp A h.2.1, ihc A h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih A h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih A h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ih A h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp A h.2.1, ihc A h.2.2.1, hv h.2.2.2.1, ihf A h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hv h.1, ihp A h.2.1, hv h.2.2.1, ihf A h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ih A h
  | bot τ ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ih A h
  | adt T αs τs ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      refine ⟨fun α hα => ?_, hl ih h.2⟩
      obtain ⟨β, hβ', rfl⟩ := List.mem_map.mp hα
      exact hv (h.1 β hβ')
  | cons T m τs υs ihτ ihυ =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨hl ihτ h.1, hl ihυ h.2⟩
  | fnPtr m C τs τ ihs ih =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn,
        BorrowCheck.BC.LftVarConstraint.openLft, List.forall_mem_map] at h ⊢
      refine ⟨fun c hc => ⟨hv (A := m :: A) (h.1 c hc).1, hv (A := m :: A) (h.1 c hc).2⟩,
        hl (A := m :: A) ihs h.2.1, ih (m :: A) h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.ClosedIn] at h ⊢
      exact ⟨ih₀ A h.1, ih₁ A h.2⟩

theorem BC.Value.closed_openBody {βs : List Lifetime} {n : Nat} (hβ : βs.length = n)
    {τ : BC.Value} (h : τ.ClosedIn [n]) : (τ.openBody (βs.map some)).ClosedIn [] :=
  BC.Value.closedIn_openLft hβ τ [] h

/-! ### Frozen lifetimes under an opened binder -/

/-- `Γ` with the lifetimes `β⃗` added as live and frozen (the constraints are
    dropped: only the frozen set matters below). Proof-only. -/
def BC.LftCtx.freezeWith (Γ : BC.LftCtx) (βs : List Lifetime) : BC.LftCtx where
  live := Γ.live ∪ βs.toFinset
  frozen := Γ.frozen ∪ βs.toFinset
  constraints := ∅
  frozenLive := Finset.union_subset_union Γ.frozenLive (Finset.Subset.refl _)
  liveValid := by simp

theorem BC.LftFrozenOrBound.openLft {Γ : BC.LftCtx} {βs : List Lifetime} {k : Nat}
    {a : Option BC.LftVar} (h : LftFrozenOrBound Γ a) :
    LftFrozenOrBound (BC.LftCtx.freezeWith Γ βs) (a.bind (BC.LftVar.openLft k (βs.map some))) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · exact h.elim
  · exact Finset.mem_union_left _ h
  · simp only [Option.bind_some, BorrowCheck.BC.LftVar.openLft]
    split
    · rcases hβ : (βs.map some)[i]? with _ | β
      · trivial
      · simp only [List.getElem?_map, Option.map_eq_some_iff] at hβ
        obtain ⟨γ, hγ, rfl⟩ := hβ
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_getElem? hγ))
    · trivial

theorem BC.LftVar.freeLifetimes_bind_openLft {βs : List Lifetime} {k : Nat}
    {a : Option BC.LftVar} {α : Lifetime}
    (h : α ∈ BC.LftVar.freeLifetimes (a.bind (BC.LftVar.openLft k (βs.map some)))) :
    α ∈ BC.LftVar.freeLifetimes a ∨ α ∈ βs := by
  rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at h
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp at h
  · left
    simpa [BorrowCheck.BC.LftVar.openLft] using h.symm
  · right
    simp only [Option.bind_some, BorrowCheck.BC.LftVar.openLft] at h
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
    (h : α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.openLft k (βs.map some) C)) :
    α ∈ BC.LftVarConstraint.lifetimes C ∨ α ∈ βs := by
  obtain ⟨c, hc, hα⟩ := BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mp h
  simp only [BorrowCheck.BC.LftVarConstraint.openLft, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  rcases hα with hα | hα
  · rcases BC.LftVar.freeLifetimes_bind_openLft hα with hα | hα
    · exact Or.inl (BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hα⟩)
    · exact Or.inr hα
  · rcases BC.LftVar.freeLifetimes_bind_openLft hα with hα | hα
    · exact Or.inl (BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hα⟩)
    · exact Or.inr hα

/-- Opening a binder at frozen lifetimes preserves deep frozenness. -/
theorem BCValueAllFrozenDeep.openLft {Γ : BC.LftCtx} {βs : List Lifetime} :
    ∀ (τ : BC.Value) (k : Nat), BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep (BC.LftCtx.freezeWith Γ βs) (τ.openLft k (βs.map some)) := by
  intro τ
  induction τ using BorrowCheck.BC.Value.induct with
  | lit => intro k _; simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep]
  | var => intro k _; simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep]
  | symbolic => intro k _; simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep]
  | bot => intro k _; simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ k (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.openLft h.1, ihp k h.2.1, ihc k h.2.2⟩
  | shrBorrow α τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.openLft h.1, ih k h.2⟩
  | mutLoan α τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.openLft h.1, ih k h.2⟩
  | shrLoan α τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.openLft h.1, ih k h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.openLft h.1, BC.LftFrozenOrBound.openLft h.2.1,
        ihp k h.2.2.1, ihc k h.2.2.2.1, ihf k h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.openLft h.1, BC.LftFrozenOrBound.openLft h.2.1,
        ihp k h.2.2.1, ihf k h.2.2.2⟩
  | box τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ih k h
  | adt T αs τs ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      exact ⟨fun α hα => BC.LftFrozenOrBound.openLft (h.1 α hα),
        fun τ hτ => ih τ hτ k (h.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      exact fun υ hυ => ihυ υ hυ k (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      refine ⟨fun α hα => ?_, fun τ' hτ' => ihs τ' hτ' (k + 1) (h.2.1 τ' hτ'),
        ih (k + 1) h.2.2⟩
      rcases BC.LftVarConstraint.lifetimes_openLft hα with hα | hα
      · exact Finset.mem_union_left _ (h.1 α hα)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hα)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨ih₀ k h.1, ih₁ k h.2⟩

theorem BC.LftFrozenOrBound.of_openLft {Γ : BC.LftCtx} {βs : List Lifetime} {k : Nat}
    {a : Option BC.LftVar} (hfresh : ∀ β ∈ βs, β ∉ BC.LftVar.freeLifetimes a)
    (h : LftFrozenOrBound (BC.LftCtx.freezeWith Γ βs)
      (a.bind (BC.LftVar.openLft k (βs.map some)))) :
    LftFrozenOrBound Γ a := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · exact h.elim
  · have hα : α ∈ Γ.frozen ∪ βs.toFinset := h
    rcases Finset.mem_union.mp hα with hα | hα
    · exact hα
    · exact (hfresh α (List.mem_toFinset.mp hα) (by simp)).elim
  · trivial

theorem BC.LftVarConstraint.lifetimes_subset_openLft {βs : List Lifetime} {k : Nat}
    {C : List BC.LftVarConstraint} {α : Lifetime} (h : α ∈ BC.LftVarConstraint.lifetimes C) :
    α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.openLft k (βs.map some) C) := by
  obtain ⟨c, hc, hα⟩ := BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mp h
  refine BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr
    ⟨⟨c.shorter.bind (BC.LftVar.openLft k (βs.map some)),
      c.longer.bind (BC.LftVar.openLft k (βs.map some))⟩,
      List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  rcases hα with hα | hα
  · left
    rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at hα ⊢
    simp [hα, BorrowCheck.BC.LftVar.openLft]
  · right
    rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at hα ⊢
    simp [hα, BorrowCheck.BC.LftVar.openLft]

/-- Conversely, deep frozenness of an opened body at lifetimes not occurring in
    it gives the deep frozenness of the body. -/
theorem BCValueAllFrozenDeep.of_openLft {Γ : BC.LftCtx} {βs : List Lifetime} :
    ∀ (τ : BC.Value) (k : Nat), (∀ β ∈ βs, β ∉ τ.allLifetimes) →
      BCValueAllFrozenDeep (BC.LftCtx.freezeWith Γ βs) (τ.openLft k (βs.map some)) →
      BCValueAllFrozenDeep Γ τ := by
  intro τ
  induction τ using BorrowCheck.BC.Value.induct with
  | lit => intro k _ _; simp only [BCValueAllFrozenDeep]
  | var => intro k _ _; simp only [BCValueAllFrozenDeep]
  | symbolic => intro k _ _; simp only [BCValueAllFrozenDeep]
  | bot => intro k _ _; simp only [BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ k (fun β hβ hm => hf β hβ (by
        simp only [BorrowCheck.BC.Value.allLifetimes]
        exact BorrowCheck.BC.Values.mem_foldl_allLifetimes hτ hm)) (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact ⟨BC.LftFrozenOrBound.of_openLft (fun β hβ => (hf β hβ).1.1) h.1,
        ihp k (fun β hβ => (hf β hβ).1.2) h.2.1, ihc k (fun β hβ => (hf β hβ).2) h.2.2⟩
  | shrBorrow α τ ih =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact ⟨BC.LftFrozenOrBound.of_openLft (fun β hβ => (hf β hβ).1) h.1,
        ih k (fun β hβ => (hf β hβ).2) h.2⟩
  | mutLoan α τ ih =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact ⟨BC.LftFrozenOrBound.of_openLft (fun β hβ => (hf β hβ).1) h.1,
        ih k (fun β hβ => (hf β hβ).2) h.2⟩
  | shrLoan α τ ih =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact ⟨BC.LftFrozenOrBound.of_openLft (fun β hβ => (hf β hβ).1) h.1,
        ih k (fun β hβ => (hf β hβ).2) h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact ⟨BC.LftFrozenOrBound.of_openLft (fun γ hγ => (hf γ hγ).1.1.1.1) h.1,
        BC.LftFrozenOrBound.of_openLft (fun γ hγ => (hf γ hγ).1.2) h.2.1,
        ihp k (fun γ hγ => (hf γ hγ).1.1.1.2) h.2.2.1,
        ihc k (fun γ hγ => (hf γ hγ).1.1.2) h.2.2.2.1,
        ihf k (fun γ hγ => (hf γ hγ).2) h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact ⟨BC.LftFrozenOrBound.of_openLft (fun γ hγ => (hf γ hγ).1.1.1) h.1,
        BC.LftFrozenOrBound.of_openLft (fun γ hγ => (hf γ hγ).1.2) h.2.1,
        ihp k (fun γ hγ => (hf γ hγ).1.1.2) h.2.2.1,
        ihf k (fun γ hγ => (hf γ hγ).2) h.2.2.2⟩
  | box τ ih =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes] at hf
      exact ih k hf h
  | adt T αs τs ih =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      refine ⟨fun α hα => BC.LftFrozenOrBound.of_openLft (fun β hβ hm => (hf β hβ).1 ?_)
        (h.1 α hα), fun τ hτ => ih τ hτ k (fun β hβ hm => (hf β hβ).2
          (BorrowCheck.BC.Values.mem_foldl_allLifetimes hτ hm)) (h.2 τ hτ)⟩
      rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at hm
      subst hm
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨_, hα, by simp [BorrowCheck.BC.LftVar.toFree?]⟩
  | cons T n τs υs ihτ ihυ =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact fun υ hυ => ihυ υ hυ k (fun β hβ hm => (hf β hβ).2
        (BorrowCheck.BC.Values.mem_foldl_allLifetimes hυ hm)) (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      refine ⟨fun α hα => ?_, fun τ' hτ' => ihs τ' hτ' (k + 1) (fun β hβ hm => (hf β hβ).1.2
          (BorrowCheck.BC.Values.mem_foldl_allLifetimes hτ' hm)) (h.2.1 τ' hτ'),
        ih (k + 1) (fun β hβ => (hf β hβ).2) h.2.2⟩
      have hα' := h.1 α (BC.LftVarConstraint.lifetimes_subset_openLft hα)
      rcases Finset.mem_union.mp hα' with hα' | hα'
      · exact hα'
      · exact ((hf α (List.mem_toFinset.mp hα')).1.1 hα).elim
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k hf h
      simp only [BorrowCheck.BC.Value.openLft, BCValueAllFrozenDeep] at h ⊢
      simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
      exact ⟨ih₀ k (fun β hβ => (hf β hβ).1) h.1, ih₁ k (fun β hβ => (hf β hβ).2) h.2⟩

/-! ### Closing a binder -/

theorem BC.LftFrozenOrBound.closeLft {Γ : BC.LftCtx} {βs : List Lifetime} {k : Nat}
    {a : Option BC.LftVar} (h : LftFrozenOrBound (BC.LftCtx.freezeWith Γ βs) a) :
    LftFrozenOrBound Γ (a.map (BC.LftVar.closeLft k βs)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · exact h.elim
  · simp only [Option.map_some, BorrowCheck.BC.LftVar.closeLft]
    split
    · trivial
    · rename_i hidx
      have hα : α ∈ Γ.frozen ∪ βs.toFinset := h
      rcases Finset.mem_union.mp hα with hα | hα
      · exact hα
      · exact absurd (List.idxOf?_eq_none_iff.mp hidx) (by
          simpa using List.mem_toFinset.mp hα)
  · trivial

theorem BC.LftVar.freeLifetimes_map_closeLft {βs : List Lifetime} {k : Nat}
    {a : Option BC.LftVar} {α : Lifetime}
    (h : α ∈ BC.LftVar.freeLifetimes (a.map (BC.LftVar.closeLft k βs))) :
    α ∈ BC.LftVar.freeLifetimes a ∧ α ∉ βs := by
  rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at h ⊢
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp at h
  · simp only [Option.map_some, BorrowCheck.BC.LftVar.closeLft, Option.some.injEq] at h
    split at h
    · cases h
    · rename_i hidx
      cases h
      exact ⟨rfl, fun hm => by simp [List.idxOf?_eq_none_iff.mp hidx] at hm⟩
  · simp [BorrowCheck.BC.LftVar.closeLft] at h

theorem BC.LftVarConstraint.lifetimes_closeLft {βs : List Lifetime} {k : Nat}
    {C : List BC.LftVarConstraint} {α : Lifetime}
    (h : α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.closeLft k βs C)) :
    α ∈ BC.LftVarConstraint.lifetimes C ∧ α ∉ βs := by
  obtain ⟨c, hc, hα⟩ := BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mp h
  simp only [BorrowCheck.BC.LftVarConstraint.closeLft, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  rcases hα with hα | hα
  · obtain ⟨hα, hn⟩ := BC.LftVar.freeLifetimes_map_closeLft hα
    exact ⟨BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hα⟩, hn⟩
  · obtain ⟨hα, hn⟩ := BC.LftVar.freeLifetimes_map_closeLft hα
    exact ⟨BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hα⟩, hn⟩

/-- Closing a binder at lifetimes frozen in the opened context preserves deep
    frozenness. -/
theorem BCValueAllFrozenDeep.closeLft {Γ : BC.LftCtx} {βs : List Lifetime} :
    ∀ (τ : BC.Value) (k : Nat), BCValueAllFrozenDeep (BC.LftCtx.freezeWith Γ βs) τ →
      BCValueAllFrozenDeep Γ (τ.closeLft k βs) := by
  intro τ
  induction τ using BorrowCheck.BC.Value.induct with
  | lit => intro k _; simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep]
  | var => intro k _; simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep]
  | symbolic => intro k _; simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep]
  | bot => intro k _; simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      exact fun τ hτ => ih τ hτ k (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.closeLft h.1, ihp k h.2.1, ihc k h.2.2⟩
  | shrBorrow α τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.closeLft h.1, ih k h.2⟩
  | mutLoan α τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.closeLft h.1, ih k h.2⟩
  | shrLoan α τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.closeLft h.1, ih k h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.closeLft h.1, BC.LftFrozenOrBound.closeLft h.2.1,
        ihp k h.2.2.1, ihc k h.2.2.2.1, ihf k h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨BC.LftFrozenOrBound.closeLft h.1, BC.LftFrozenOrBound.closeLft h.2.1,
        ihp k h.2.2.1, ihf k h.2.2.2⟩
  | box τ ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ih k h
  | adt T αs τs ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      exact ⟨fun α hα => BC.LftFrozenOrBound.closeLft (h.1 α hα),
        fun τ hτ => ih τ hτ k (h.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      exact fun υ hυ => ihυ υ hυ k (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep, List.forall_mem_map]
        at h ⊢
      refine ⟨fun α hα => ?_, fun τ' hτ' => ihs τ' hτ' (k + 1) (h.2.1 τ' hτ'),
        ih (k + 1) h.2.2⟩
      obtain ⟨hα, hn⟩ := BC.LftVarConstraint.lifetimes_closeLft hα
      rcases Finset.mem_union.mp (h.1 α hα) with hα | hα
      · exact hα
      · exact (hn (List.mem_toFinset.mp hα)).elim
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k h
      simp only [BorrowCheck.BC.Value.closeLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨ih₀ k h.1, ih₁ k h.2⟩

/-! ### Re-opening a closed binder at other lifetimes

`open(δ⃗, close(β⃗, τ))` renames `β⃗` into `δ⃗` on the non-layout positions of a
valid type. -/

/-- `close(β⃗)` then `open(δ⃗)` at the binder `k`, on an optional lifetime. -/
def BC.LftVar.closeOpen (k : Nat) (βs δs : List Lifetime) (x : Option BC.LftVar) :
    Option BC.LftVar :=
  (x.map (BC.LftVar.closeLft k βs)).bind (BC.LftVar.openLft k (δs.map some))

theorem BC.LftVar.openLft_closeOpen_comm {j k : Nat} (hjk : j ≠ k)
    {βs δs γs : List Lifetime} (hdisj : ∀ γ ∈ γs, γ ∉ βs) (x : Option BC.LftVar) :
    (BC.LftVar.closeOpen k βs δs x).bind (BC.LftVar.openLft j (γs.map some)) =
      BC.LftVar.closeOpen k βs δs (x.bind (BC.LftVar.openLft j (γs.map some))) := by
  have hkj : k ≠ j := Ne.symm hjk
  rcases x with _ | ⟨a⟩ | ⟨d, i⟩
  · rfl
  · rcases hidx : βs.idxOf? a with _ | i
    · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft, hidx,
        BorrowCheck.BC.LftVar.openLft]
    · rcases hδ : δs[i]? with _ | δ
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft, hidx,
          BorrowCheck.BC.LftVar.openLft, hδ, hkj]
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft, hidx,
          BorrowCheck.BC.LftVar.openLft, hδ, BorrowCheck.BC.LftVar.ofOpt]
  · by_cases hdk : d = k
    · subst hdk
      rcases hδ : δs[i]? with _ | δ
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft,
          BorrowCheck.BC.LftVar.openLft, hδ, hkj]
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft,
          BorrowCheck.BC.LftVar.openLft, hδ, hkj, BorrowCheck.BC.LftVar.ofOpt]
    · by_cases hdj : d = j
      · subst hdj
        rcases hγ : γs[i]? with _ | γ
        · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft,
            BorrowCheck.BC.LftVar.openLft, hγ, hdk]
        · have hγβ : γ ∉ βs := hdisj γ (List.mem_of_getElem? hγ)
          simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft,
            BorrowCheck.BC.LftVar.openLft, hγ, hdk, BorrowCheck.BC.LftVar.ofOpt,
            List.idxOf?_eq_none_iff.mpr hγβ]
      · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft,
          BorrowCheck.BC.LftVar.openLft, hdk, hdj]

/-- `close(β⃗)` then `open(δ⃗)` at the binder `k`, on a type. -/
def BC.Value.closeOpen (k : Nat) (βs δs : List Lifetime) (τ : BC.Value) : BC.Value :=
  (τ.closeLft k βs).openLft k (δs.map some)

theorem BC.LftVarConstraint.openLft_closeOpen_comm {j k : Nat} (hjk : j ≠ k)
    {βs δs γs : List Lifetime} (hdisj : ∀ γ ∈ γs, γ ∉ βs) (C : List BC.LftVarConstraint) :
    BC.LftVarConstraint.openLft j (γs.map some)
        (BC.LftVarConstraint.openLft k (δs.map some) (BC.LftVarConstraint.closeLft k βs C)) =
      BC.LftVarConstraint.openLft k (δs.map some) (BC.LftVarConstraint.closeLft k βs
        (BC.LftVarConstraint.openLft j (γs.map some) C)) := by
  simp only [BorrowCheck.BC.LftVarConstraint.openLft, BorrowCheck.BC.LftVarConstraint.closeLft,
    List.map_map]
  refine List.map_congr_left fun c _ => ?_
  have h1 := BC.LftVar.openLft_closeOpen_comm hjk (δs := δs) hdisj c.shorter
  have h2 := BC.LftVar.openLft_closeOpen_comm hjk (δs := δs) hdisj c.longer
  simp only [BC.LftVar.closeOpen] at h1 h2
  simp only [Function.comp_apply, h1, h2]

/-- Opening another binder commutes with re-opening a closed binder. -/
theorem BC.Value.openLft_closeOpen_comm {βs δs γs : List Lifetime}
    (hdisj : ∀ γ ∈ γs, γ ∉ βs) (τ : BC.Value) :
    ∀ (j k : Nat), j ≠ k →
      (BC.Value.closeOpen k βs δs τ).openLft j (γs.map some) =
        BC.Value.closeOpen k βs δs (τ.openLft j (γs.map some)) := by
  have hv := fun {j k : Nat} (h : j ≠ k) (x : Option BC.LftVar) =>
    BC.LftVar.openLft_closeOpen_comm h (δs := δs) hdisj x
  simp only [BC.LftVar.closeOpen] at hv
  simp only [BC.Value.closeOpen]
  apply BorrowCheck.BC.Value.rec
    (motive_1 := fun τ => ∀ (j k : Nat), j ≠ k →
      ((τ.closeLft k βs).openLft k (δs.map some)).openLft j (γs.map some) =
        ((τ.openLft j (γs.map some)).closeLft k βs).openLft k (δs.map some))
    (motive_2 := fun τs => ∀ (j k : Nat), j ≠ k →
      ((τs.map (BC.Value.closeLft k βs)).map (BC.Value.openLft k (δs.map some))).map
          (BC.Value.openLft j (γs.map some)) =
        ((τs.map (BC.Value.openLft j (γs.map some))).map (BC.Value.closeLft k βs)).map
          (BC.Value.openLft k (δs.map some)))
    (t := τ)
  case lit | var | symbolic =>
    intros; simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
  case tuple =>
    intro τs ih j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ih j k h]
  case mutBorrow =>
    intro α p q ihp ihq j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ihp j k h,
      ihq j k h, hv h]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ih j k h, hv h]
  case resBorrow =>
    intro α p β fr ihp ihf j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ihp j k h,
      ihf j k h, hv h]
  case resLoan =>
    intro α p q β fr ihp ihq ihf j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ihp j k h,
      ihq j k h, ihf j k h, hv h]
  case box | bot =>
    intro v ih j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ih j k h]
  case adt =>
    intro T αs vs ih j k h
    have ih' := ih j k h
    simp only [List.map_map] at ih'
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, List.map_map, ih']
    refine congrArg₂ _ (List.map_congr_left fun a _ => ?_) rfl
    simp only [Function.comp_apply, hv h]
  case cons =>
    intro T n vs ws ihv ihw j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ihv j k h,
      ihw j k h]
  case fnPtr =>
    intro n C vs v ihs ih j k h
    have h' : j + 1 ≠ k + 1 := by omega
    have hC := BC.LftVarConstraint.openLft_closeOpen_comm h' (δs := δs) hdisj C
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ihs _ _ h',
      ih _ _ h', hC]
  case ifThenElse =>
    intro s v w ihv ihw j k h
    simp only [BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft, ihv j k h,
      ihw j k h]
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs j k h
    simp only [List.map_cons, ih j k h, ihs j k h]

theorem BC.LftLiveOpt.closeOpen {Γ₁ Γ₂ : BC.LftCtx} {βs δs : List Lifetime}
    (hlen : βs.length = δs.length)
    (hmap : ∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α))
    (k : Nat) {x : Option BC.LftVar} (h : BC.LftLiveOpt Γ₁ x) :
    BC.LftLiveOpt Γ₂ (BC.LftVar.closeOpen k βs δs x) := by
  rcases x with _ | ⟨a⟩ | ⟨d, i⟩
  · trivial
  · have ha := hmap a h
    rcases hidx : βs.idxOf? a with _ | i
    · simp only [BC.Lifetime.listMap, hidx] at ha
      simpa [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft, hidx,
        BorrowCheck.BC.LftVar.openLft, BorrowCheck.BC.LftLiveOpt] using ha
    · have hi : i < δs.length := by
        rw [← hlen]; exact List.idxOf?_eq_some_iff.mp hidx |>.1 |> fun h => by
          simpa using h
      simp only [BC.Lifetime.listMap, hidx, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some] at ha
      simpa [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft, hidx,
        BorrowCheck.BC.LftVar.openLft, List.getElem?_eq_getElem hi,
        BorrowCheck.BC.LftVar.ofOpt, BorrowCheck.BC.LftLiveOpt] using ha
  · exact h.elim

theorem BC.LftVarConstraint.AllValid.closeOpen {Γ₁ Γ₂ : BC.LftCtx} {βs δs : List Lifetime}
    (hlen : βs.length = δs.length)
    (hmap : ∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α))
    (k : Nat) {C : List BC.LftVarConstraint} (h : BC.LftVarConstraint.AllValid Γ₁ C) :
    BC.LftVarConstraint.AllValid Γ₂
      (BC.LftVarConstraint.openLft k (δs.map some) (BC.LftVarConstraint.closeLft k βs C)) := by
  intro c hc
  simp only [BorrowCheck.BC.LftVarConstraint.openLft, BorrowCheck.BC.LftVarConstraint.closeLft,
    List.map_map, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨BC.LftLiveOpt.closeOpen hlen hmap k (h c₀ hc₀).1,
    BC.LftLiveOpt.closeOpen hlen hmap k (h c₀ hc₀).2⟩

/-- Re-opening a closed binder at other lifetimes preserves validity, along the
    induced lifetime map. -/
theorem BC.Value.AllValidLifetimes.closeOpen {βs δs : List Lifetime}
    (hlen : βs.length = δs.length) :
    ∀ (τ : BC.Value) (k : Nat) {Γ₁ Γ₂ : BC.LftCtx},
      (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α)) →
      τ.AllValidLifetimes Γ₁ → (BC.Value.closeOpen k βs δs τ).AllValidLifetimes Γ₂ := by
  have hv := @BC.LftLiveOpt.closeOpen
  simp only [BC.LftVar.closeOpen] at hv
  have hlist : ∀ {τs : List BC.Value} (k : Nat),
      (∀ τ ∈ τs, ∀ (k : Nat) {Γ₁ Γ₂ : BC.LftCtx},
        (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α)) →
        τ.AllValidLifetimes Γ₁ → (BC.Value.closeOpen k βs δs τ).AllValidLifetimes Γ₂) →
      ∀ {Γ₁ Γ₂ : BC.LftCtx},
        (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α)) →
        BC.Values.AllValidLifetimes Γ₁ τs →
          BC.Values.AllValidLifetimes Γ₂
            ((τs.map (BC.Value.closeLft k βs)).map (BC.Value.openLft k (δs.map some))) := by
    intro τs k ih Γ₁ Γ₂ hmap h
    rw [BorrowCheck.BC.Values.allValid_iff] at h ⊢
    intro τ' hτ'
    simp only [List.map_map, List.mem_map] at hτ'
    obtain ⟨τ, hτ, rfl⟩ := hτ'
    exact ih τ hτ k hmap (h τ hτ)
  intro τ
  induction τ using BorrowCheck.BC.Value.induct_open with
  | lit | var | symbolic | bot =>
      intros; simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft,
        BorrowCheck.BC.Value.closeLft]; rw [BorrowCheck.BC.Value.AllValidLifetimes]; trivial
  | tuple τs ih =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact hlist k ih hmap h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact ⟨hv hlen hmap k h.1, ihp k hmap h.2.1, ihc k hmap h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact ⟨hv hlen hmap k h.1, ih k hmap h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact ⟨hv hlen hmap k h.1, hv hlen hmap k h.2.1, ihp k hmap h.2.2.1,
        ihc k hmap h.2.2.2.1, ihf k hmap h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact ⟨hv hlen hmap k h.1, hv hlen hmap k h.2.1, ihp k hmap h.2.2.1, ihf k hmap h.2.2.2⟩
  | box τ ih =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact ih k hmap h
  | adt T αs τs ih =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      refine ⟨fun α hα => ?_, hlist k ih hmap h.2⟩
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hα
      obtain ⟨a, ha, rfl⟩ := hα
      exact hv hlen hmap k (h.1 a ha)
  | cons T n τs υs _ ihυ =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact hlist k ihυ hmap h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k Γ₁ Γ₂ hmap h
      simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft, BorrowCheck.BC.Value.closeLft]
      rw [BorrowCheck.BC.Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ k hmap h.1, ih₁ k hmap h.2⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro k Γ₁ Γ₂ hmap h
      have hdef : BC.Value.closeOpen k βs δs (BC.Value.fnPtr n C τs τ) =
          BC.Value.fnPtr n
            (BC.LftVarConstraint.openLft (k + 1) (δs.map some)
              (BC.LftVarConstraint.closeLft (k + 1) βs C))
            (τs.map (BC.Value.closeOpen (k + 1) βs δs))
            (BC.Value.closeOpen (k + 1) βs δs τ) := by
        simp only [BC.Value.closeOpen, BorrowCheck.BC.Value.openLft,
          BorrowCheck.BC.Value.closeLft, List.map_map]
        rfl
      rw [hdef]
      set X := BC.Value.fnPtr n
            (BC.LftVarConstraint.openLft (k + 1) (δs.map some)
              (BC.LftVarConstraint.closeLft (k + 1) βs C))
            (τs.map (BC.Value.closeOpen (k + 1) βs δs))
            (BC.Value.closeOpen (k + 1) βs δs τ) with hX
      obtain ⟨γs, hγlen, hγnd, hγout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (Γ₂.lifetimes ∪ X.allLifetimes ∪ βs.toFinset) n
      have hγ : BC.Fresh n γs (Γ₂.lifetimes ∪ X.allLifetimes) :=
        ⟨hγlen, hγnd, Finset.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨hxγ, hxX⟩ := Finset.mem_inter.mp hx
          exact hγout x (List.mem_toFinset.mp hxγ) (Finset.mem_union_left _ hxX)⟩
      have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ hγ hβ =>
        hγout γ hγ (Finset.mem_union_right _ (List.mem_toFinset.mpr hβ))
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := BC.Value.AllValidLifetimes.fnPtr_at h hγlen
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (γs.map some)
      have hmap' : ∀ α, BC.LftLive (Γ₁.addLives γs) α →
          BC.LftLive (Γ₂.addLives γs) (BC.Lifetime.listMap βs δs α) := by
        intro α ha
        rcases BC.LftLive.addLives_iff.mp ha with ha | ha
        · exact BC.LftLive.addLives_iff.mpr (Or.inl (hmap α ha))
        · rw [BC.Lifetime.listMap_of_not_mem (hγβ α ha)]
          exact BC.LftLive.addLives_iff.mpr (Or.inr ha)
      have hk : (0 : Nat) ≠ k + 1 := by omega
      refine BC.Value.AllValidLifetimes.fnPtr_intro hγ ⟨?_, ?_, ?_⟩
      · have hc := BC.LftVarConstraint.openLft_closeOpen_comm hk (δs := δs) hγβ C
        simp only [BorrowCheck.BC.LftVarConstraint.openBody]
        rw [hc]
        exact BC.LftVarConstraint.AllValid.closeOpen hlen hmap' (k + 1) hC₁
      · rw [BorrowCheck.BC.Values.allValid_iff] at hτs₁ ⊢
        intro σ' hσ'
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hσ'
        obtain ⟨σ, hσ, rfl⟩ := hσ'
        simp only [BorrowCheck.BC.Value.openBody]
        rw [BC.Value.openLft_closeOpen_comm hγβ σ 0 (k + 1) hk]
        exact ihτs σ hσ (k + 1) hmap' (hτs₁ _ (List.mem_map_of_mem hσ))
      · simp only [BorrowCheck.BC.Value.openBody]
        rw [BC.Value.openLft_closeOpen_comm hγβ τ 0 (k + 1) hk]
        exact ihτ (k + 1) hmap' hτ₁

end BorrowCheck.LLBCA

end
