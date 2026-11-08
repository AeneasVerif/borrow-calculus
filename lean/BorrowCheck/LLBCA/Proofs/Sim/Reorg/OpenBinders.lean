module

public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.Tactics.SubstFree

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
  | none => exact BorrowCheck.BC.LftLiveOpt_none
  | some a =>
      exact BorrowCheck.BC.LftLiveOpt_some.mpr (hlive a (BorrowCheck.BC.LftLiveOpt_some.mp ha))

theorem BC.LftVarConstraint.AllValid.rename {Γ Γ' : BC.LftCtx}
    {σ : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α)) {C : List BC.LftVarConstraint}
    (h : BC.LftVarConstraint.AllValid Γ C) :
    BC.LftVarConstraint.AllValid Γ' (BC.LftVarConstraint.substLifetimes σ C) := by
  have hopt : ∀ a : Option Lifetime, BC.LftLiveOpt Γ a → BC.LftLiveOpt Γ' (a.map σ) := by
    intro a ha
    rcases a with _ | a
    · exact BorrowCheck.BC.LftLiveOpt_none
    · exact BorrowCheck.BC.LftLiveOpt_some.mpr (hlive a (BorrowCheck.BC.LftLiveOpt_some.mp ha))
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := BorrowCheck.BC.LftVarConstraint.mem_substLifetimes.mp hc
  obtain ⟨α, β, hc, hα, hβ⟩ := h c₀ hc₀
  subst hc
  exact ⟨α.map σ, β.map σ, by simp only [BorrowCheck.BC.LftVar.map_rename_bind],
    hopt _ hα, hopt _ hβ⟩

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

/-- A lifetime valid in `Γ` stays valid in `Γ ∪ {βs}`. -/
theorem BC.LftLiveOptV.addLives {Γ : BC.LftCtx} {βs : List Lifetime} {α : Option BC.LftVar}
    (h : BC.LftLiveOptV Γ α) : BC.LftLiveOptV (Γ.addLives βs) α := by
  rcases α with _ | (a | b)
  · exact BorrowCheck.BC.LftLiveOptV_none
  · exact BorrowCheck.BC.LftLiveOptV_free.mpr
      (BC.LftLive.addLives_iff.mpr (Or.inl (BorrowCheck.BC.LftLiveOptV_free.mp h)))
  · exact BorrowCheck.BC.LftLiveOptV_bound

/-- The opening lifetimes `βs` are valid in `Γ ∪ {βs}`. -/
theorem BC.LftLiveOptV.opening_addLives {Γ : BC.LftCtx} {βs : List Lifetime} :
    ∀ β ∈ βs.map some, BC.LftLiveOptV (Γ.addLives βs) (BC.LftVar.ofOpt β) := by
  intro β hβ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  exact BorrowCheck.BC.LftLiveOptV_free.mpr (BC.LftLive.addLives_iff.mpr (Or.inr hb))

/-- `Γ ⊢ valid(fn_ptr)` holds at *every* choice of opening lifetimes `βs` at
    which the opened constraints are closed: the opened body only mentions the
    lifetimes of the type, which are valid, and the opening lifetimes, which are
    made live. -/
theorem BC.Value.AllValidLifetimes.fnPtr_at {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value}
    (h : (BC.Value.fnPtr n C τs τ).AllValidLifetimes Γ) {βs : List Lifetime}
    (hCl : BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C)) :
    BC.FnPtrValidAt Γ C τs τ βs := by
  obtain ⟨hC, hτs, hτ⟩ := BorrowCheck.BC.Value.AllValidLifetimes_fnPtr.mp h
  have hopen : ∀ (k : Nat) (σ : BC.Value), σ.AllValidLifetimes Γ →
      (σ.openLft k (βs.map some)).AllValidLifetimes (Γ.addLives βs) := fun k σ hσ =>
    BorrowCheck.BC.Value.allLifetimes_openLft (fun _ hα => BC.LftLiveOptV.addLives hα)
      BC.LftLiveOptV.opening_addLives σ hσ k
  have hvar : ∀ x : Option BC.LftVar, BC.LftLiveOptV Γ x → BC.LftVar.Closed
      (x.bind (BC.LftVar.openLft 0 (βs.map some))) →
      BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.toFree? (x.bind (BC.LftVar.openLft 0 (βs.map some)))) := by
    intro x hx hcl
    have hv : BC.LftLiveOptV (Γ.addLives βs) (x.bind (BC.LftVar.openLft 0 (βs.map some))) := by
      rcases BorrowCheck.BC.LftVar.bind_openLft_cases 0 (βs.map some) x with he | ⟨β, hβ, he⟩
      · rw [he]
        exact BC.LftLiveOptV.addLives hx
      · rw [he]
        exact BC.LftLiveOptV.opening_addLives β hβ
    rw [← BorrowCheck.BC.LftVar.ofOpt_toFree?_of_closed hcl] at hv
    exact BorrowCheck.BC.LftLiveOptV_ofOpt.mp hv
  refine ⟨?_, ?_, hopen 0 τ hτ⟩
  · intro c hc
    have hcl := hCl c hc
    simp only [BorrowCheck.BC.LftVarConstraint.openBody, BorrowCheck.BC.LftVarConstraint.openLft,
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
theorem BC.Value.AllValidLifetimes.fnPtr_intro {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value} {βs : List Lifetime}
    (hβ : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).lifetimes))
    (h : BC.FnPtrValidAt Γ C τs τ βs) :
    (BC.Value.fnPtr n C τs τ).AllValidLifetimes Γ := by
  have hback : ∀ a ∈ (BC.Value.fnPtr n C τs τ).lifetimes,
      BC.LftLive (Γ.addLives βs) a → BC.LftLive Γ a := fun a ha hl =>
    (BC.LftLive.addLives_iff.mp hl).resolve_right
      fun hb => hβ.not_mem hb (Finset.mem_union_right _ ha)
  have hval : ∀ σ : BC.Value, (∀ a ∈ σ.lifetimes, a ∈ (BC.Value.fnPtr n C τs τ).lifetimes) →
      (σ.openBody (βs.map some)).AllValidLifetimes (Γ.addLives βs) →
      σ.AllValidLifetimes Γ := by
    intro σ hsub hσ
    rw [BorrowCheck.BC.Value.allValidLifetimes_iff_lifetimes] at hσ ⊢
    exact fun a ha => hback a (hsub a ha)
      (hσ a ((BorrowCheck.BC.Value.mem_lifetimes_openLft βs σ 0 a).1 ha))
  obtain ⟨hCv, hτsv, hτv⟩ := BorrowCheck.BC.Value.lifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  have hend : ∀ c ∈ C, ∀ x : Option BC.LftVar,
      (x = c.shorter ∨ x = c.longer) →
      (∃ α : Option Lifetime, x.bind (BC.LftVar.openLft 0 (βs.map some)) = BC.LftVar.ofOpt α ∧
        BC.LftLiveOpt (Γ.addLives βs) α) → BC.LftLiveOptV Γ x := by
    intro c hc x hx ⟨α, he, hα⟩
    rcases x with _ | (a | b)
    · exact BorrowCheck.BC.LftLiveOptV_none
    · simp only [Option.bind_some, BorrowCheck.BC.LftVar.openLft] at he
      have ha : α = some a := by
        rcases α with _ | α
        · cases he
        · simp only [BorrowCheck.BC.LftVar.ofOpt, Option.map_some, Option.some.injEq,
            BorrowCheck.BC.LftVar.free.injEq] at he
          rw [he]
      subst ha
      refine BorrowCheck.BC.LftLiveOptV_free.mpr
        (hback a (hCv a ?_) (BorrowCheck.BC.LftLiveOpt_some.mp hα))
      refine BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, ?_⟩
      rcases hx with hx | hx
      · exact Or.inl (by
          rw [← hx]
          simp [BorrowCheck.BC.LftVar.freeLifetimes, BorrowCheck.BC.LftVar.toFree?])
      · exact Or.inr (by
          rw [← hx]
          simp [BorrowCheck.BC.LftVar.freeLifetimes, BorrowCheck.BC.LftVar.toFree?])
    · exact BorrowCheck.BC.LftLiveOptV_bound
  refine BorrowCheck.BC.Value.AllValidLifetimes_fnPtr.mpr ⟨fun c hc => ?_, fun τ' hτ' => ?_, ?_⟩
  · have hmem : (⟨c.shorter.bind (BC.LftVar.openLft 0 (βs.map some)),
        c.longer.bind (BC.LftVar.openLft 0 (βs.map some))⟩ : BC.LftVarConstraint) ∈
        BC.LftVarConstraint.openBody (βs.map some) C := List.mem_map_of_mem hc
    obtain ⟨α, β, he, hα, hβ'⟩ := h.1 _ hmem
    simp only [BorrowCheck.BC.LftVarConstraint.mk.injEq,
      BorrowCheck.BC.LftVar.monadLift_eq_ofOpt] at he
    exact ⟨hend c hc _ (Or.inl rfl) ⟨α, he.1, hα⟩, hend c hc _ (Or.inr rfl) ⟨β, he.2, hβ'⟩⟩
  · exact hval τ' (hτsv τ' hτ') (h.2.1 _ (List.mem_map_of_mem hτ'))
  · exact hval τ hτv h.2.2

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

/-- Validity in two contexts gives validity in any context making live the
    lifetimes live in both (e.g. their intersection, or a larger context). -/
theorem BC.Value.AllValidLifetimes.of_both :
    ∀ (τ : BC.Value) {Γ₁ Γ₂ Γ₃ : BC.LftCtx},
      (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ α → BC.LftLive Γ₃ α) →
      τ.AllValidLifetimes Γ₁ → τ.AllValidLifetimes Γ₂ → τ.AllValidLifetimes Γ₃ := by
  intro τ Γ₁ Γ₂ Γ₃ hmap h₁ h₂
  rw [BorrowCheck.BC.Value.allValidLifetimes_iff_lifetimes] at h₁ h₂ ⊢
  exact fun a ha => hmap a (h₁ a ha) (h₂ a ha)

/-! ### Opening preserves closedness -/

theorem BC.LftVar.closedIn_openLft {A : List Nat} {βs : List Lifetime} {n : Nat}
    (hβ : βs.length = n) {a : Option BC.LftVar} (h : BC.LftVar.ClosedIn (A ++ [n]) a) :
    BC.LftVar.ClosedIn A (a.bind (BC.LftVar.openLft A.length (βs.map some))) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [Option.bind_some, BorrowCheck.BC.LftVar.openLft]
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

/-! ### Closing a binder -/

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

theorem BC.LftVar.closeOpen_ofOpt {βs δs : List Lifetime}
    (hlen : βs.length = δs.length) (k : Nat) (a : Option Lifetime) :
    BC.LftVar.closeOpen k βs δs (BC.LftVar.ofOpt a) =
      BC.LftVar.ofOpt (a.map (BC.Lifetime.listMap βs δs)) := by
  rcases a with _ | a
  · rfl
  · rcases hidx : βs.idxOf? a with _ | i
    · simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft, hidx,
        BorrowCheck.BC.LftVar.openLft, BC.Lifetime.listMap, BorrowCheck.BC.LftVar.ofOpt]
    · have hi : i < δs.length := by
        rw [← hlen]; exact List.idxOf?_eq_some_iff.mp hidx |>.1 |> fun h => by
          simpa using h
      simp [BC.LftVar.closeOpen, BorrowCheck.BC.LftVar.closeLft, hidx,
        BorrowCheck.BC.LftVar.openLft, List.getElem?_eq_getElem hi, BC.Lifetime.listMap,
        List.getD_eq_getElem?_getD, BorrowCheck.BC.LftVar.ofOpt]

theorem BC.LftVarConstraint.AllValid.closeOpen {Γ₁ Γ₂ : BC.LftCtx} {βs δs : List Lifetime}
    (hlen : βs.length = δs.length)
    (hmap : ∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α))
    (k : Nat) {C : List BC.LftVarConstraint} (h : BC.LftVarConstraint.AllValid Γ₁ C) :
    BC.LftVarConstraint.AllValid Γ₂
      (BC.LftVarConstraint.openLft k (δs.map some) (BC.LftVarConstraint.closeLft k βs C)) := by
  have hopt : ∀ a : Option Lifetime, BC.LftLiveOpt Γ₁ a →
      BC.LftLiveOpt Γ₂ (a.map (BC.Lifetime.listMap βs δs)) := by
    intro a ha
    rcases a with _ | a
    · exact BorrowCheck.BC.LftLiveOpt_none
    · exact BorrowCheck.BC.LftLiveOpt_some.mpr (hmap a (BorrowCheck.BC.LftLiveOpt_some.mp ha))
  intro c hc
  simp only [BorrowCheck.BC.LftVarConstraint.openLft, BorrowCheck.BC.LftVarConstraint.closeLft,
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
theorem BC.Value.allLifetimes_closeLft {P Q : Option BC.LftVar → Prop} {βs : List Lifetime}
    (hPQ : ∀ k α, P α → Q (α.map (BC.LftVar.closeLft k βs))) :
    ∀ τ : BC.Value, τ.allLifetimes P → ∀ k, (τ.closeLft k βs).allLifetimes Q := by
  intro τ
  induction τ using BorrowCheck.BC.Value.induct with
  | lit => simp [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
  | var => simp [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact fun ⟨hα, hp, hc⟩ k => ⟨hPQ k α hα, ihp hp k, ihc hc k⟩
  | mutLoan α τ ih =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact fun ⟨hα, h⟩ k => ⟨hPQ k α hα, ih h k⟩
  | shrBorrow α τ ih =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact fun ⟨hα, h⟩ k => ⟨hPQ k α hα, ih h k⟩
  | shrLoan α τ ih =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact fun ⟨hα, h⟩ k => ⟨hPQ k α hα, ih h k⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact fun ⟨hα, hp, hβ, hf⟩ k => ⟨hPQ k α hα, ihp hp k, hPQ k β hβ, ihf hf k⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact fun ⟨hα, hp, hc, hβ, hf⟩ k =>
        ⟨hPQ k α hα, ihp hp k, ihc hc k, hPQ k β hβ, ihf hf k⟩
  | box τ ih =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes,
        List.forall_mem_map]
      exact fun h k τ hτ => ih τ hτ (h τ hτ) k
  | adt T αs τs ih =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes,
        List.forall_mem_map]
      exact fun ⟨hαs, hτs⟩ k =>
        ⟨fun α' hα' => hPQ k α' (hαs α' hα'), fun τ hτ => ih τ hτ (hτs τ hτ) k⟩
  | cons T n τs υs _ ihυ =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes,
        List.forall_mem_map]
      exact fun h k υ hυ => ihυ υ hυ (h υ hυ) k
  | bot => simp [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes,
        BorrowCheck.BC.LftVarConstraint.closeLft, List.forall_mem_map]
      exact fun ⟨hC, hτs, hτ⟩ k =>
        ⟨fun c hc => ⟨hPQ (k + 1) _ (hC c hc).1, hPQ (k + 1) _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ') (k + 1), ih hτ (k + 1)⟩
  | symbolic => simp [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BorrowCheck.BC.Value.closeLft, BorrowCheck.BC.Value.allLifetimes]
      exact fun ⟨h₀, h₁⟩ k => ⟨ih₀ h₀ k, ih₁ h₁ k⟩

/-- Re-opening a closed binder at other lifetimes preserves validity, along the
    induced lifetime map, when the new opening lifetimes are live. -/
theorem BC.Value.AllValidLifetimes.closeOpen {βs δs : List Lifetime} :
    ∀ (τ : BC.Value) (k : Nat) {Γ₁ Γ₂ : BC.LftCtx},
      (∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ (BC.Lifetime.listMap βs δs α)) →
      (∀ δ ∈ δs, BC.LftLive Γ₂ δ) →
      τ.AllValidLifetimes Γ₁ → (BC.Value.closeOpen k βs δs τ).AllValidLifetimes Γ₂ := by
  intro τ k Γ₁ Γ₂ hmap hδ h
  have hclose : (τ.closeLft k βs).AllValidLifetimes Γ₂ := by
    refine BC.Value.allLifetimes_closeLft (fun j α hα => ?_) τ h k
    rcases α with _ | (a | b)
    · exact BorrowCheck.BC.LftLiveOptV_none
    · simp only [Option.map_some, BorrowCheck.BC.LftVar.closeLft]
      cases hi : βs.idxOf? a with
      | some i => trivial
      | none =>
          have ha := hmap a (BorrowCheck.BC.LftLiveOptV_free.mp hα)
          rw [BC.Lifetime.listMap_of_not_mem (List.idxOf?_eq_none_iff.mp hi)] at ha
          exact BorrowCheck.BC.LftLiveOptV_free.mpr ha
    · trivial
  refine BorrowCheck.BC.Value.allLifetimes_openLft (fun _ hα => hα) (fun β hβ => ?_) _ hclose k
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  exact BorrowCheck.BC.LftLiveOptV_free.mpr (hδ b hb)

end BorrowCheck.LLBCA

end
