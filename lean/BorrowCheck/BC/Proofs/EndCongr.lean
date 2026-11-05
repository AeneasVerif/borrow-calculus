/-
  BorrowCheck.BC.Proofs.EndCongr — lifetime ending only depends on the liveness
  of the lifetimes of the ended type: it can be moved to any context agreeing
  with the original one on these lifetimes (in particular to a context extended
  with fresh live lifetimes). The fresh lifetimes opening a function pointer are
  re-chosen with `Value.EndLifetimes.fnPtr_at`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.EndRename

@[expose] public section

namespace BorrowCheck.BC

/-- The free lifetimes of opened constraints are those of the constraints and
    the opening lifetimes. -/
theorem LftVarConstraint.mem_openFree {βs : List Lifetime} {C : List LftVarConstraint}
    {c : LftOptConstraint} (hc : c ∈ LftVarConstraint.openFree (βs.map some) C) {x : Lifetime}
    (hx : c.shorter = some x ∨ c.longer = some x) :
    x ∈ LftVarConstraint.lifetimes C ∨ x ∈ βs := by
  simp only [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
    List.map_map, List.mem_map, Function.comp_apply] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  simp only [LftVarConstraint.toFree] at hx
  have hfree : ∀ a : Option LftVar, LftVar.toFree? a = some x → x ∈ LftVar.freeLifetimes a := by
    intro a ha
    simp [LftVar.freeLifetimes, ha]
  rcases hx with hx | hx
  · rcases LftVar.mem_freeLifetimes_openLft (hfree _ hx) with h | h
    · exact Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl h⟩)
    · exact Or.inr h
  · rcases LftVar.mem_freeLifetimes_openLft (hfree _ hx) with h | h
    · exact Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr h⟩)
    · exact Or.inr h

/-- Two contexts agree on the liveness of the lifetimes of `S`. -/
def LftCtx.AgreeOn (Γ Γ₂ : LftCtx) (S : Finset Lifetime) : Prop :=
  ∀ x ∈ S, x ∈ Γ.live ↔ x ∈ Γ₂.live

theorem LftCtx.AgreeOn.mono {Γ Γ₂ : LftCtx} {S S' : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    (hS : S' ⊆ S) : Γ.AgreeOn Γ₂ S' := fun x hx => h x (hS hx)

theorem LftCtx.AgreeOn.addLives {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    (βs : List Lifetime) : (Γ.addLives βs).AgreeOn (Γ₂.addLives βs) (S ∪ βs.toFinset) := by
  intro x hx
  rw [LftCtx.addLives_live, LftCtx.addLives_live]
  simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
  by_cases hβ : x ∈ βs
  · simp [hβ]
  · rcases hx with hx | hx
    · simp only [hβ, or_false]; exact h x hx
    · exact absurd hx hβ

theorem LftCtx.AgreeOn.lftDead {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    {α : Option Lifetime} (hα : ∀ x, α = some x → x ∈ S) (hd : LftDead Γ α) : LftDead Γ₂ α := by
  cases hd with
  | empty => exact .empty
  | @mem x hx => exact .mem fun h₂ => hx ((h x (hα x rfl)).mpr h₂)

theorem LftCtx.AgreeOn.liveNonempty {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    {α : Option Lifetime} (hα : ∀ x, α = some x → x ∈ S) (hl : LftLiveNonempty Γ α) :
    LftLiveNonempty Γ₂ α := by
  rcases α with _ | x
  · exact hl
  · exact (h x (hα x rfl)).mp hl

theorem LftCtx.AgreeOn.endLft {Γ Γ₂ : LftCtx} {S : Finset Lifetime} (h : Γ.AgreeOn Γ₂ S)
    {α : Option Lifetime} (hα : ∀ x, α = some x → x ∈ S) : Γ.endLft α = Γ₂.endLft α := by
  have hsymm : Γ₂.AgreeOn Γ S := fun x hx => (h x hx).symm
  by_cases hd : LftDead Γ α
  · rw [LftCtx.endLft, if_pos hd, LftCtx.endLft, if_pos (h.lftDead hα hd)]
  · rw [LftCtx.endLft, if_neg hd, LftCtx.endLft, if_neg (fun hd₂ => hd (hsymm.lftDead hα hd₂))]

/-- Ending the opened constraints of a function pointer only depends on the
    liveness of their lifetimes. -/
theorem LftCtx.AgreeOn.endConstraints_openFree {Γ Γ₂ : LftCtx} {βs : List Lifetime}
    {C : List LftVarConstraint}
    (h : Γ.AgreeOn Γ₂ (LftVarConstraint.lifetimes C ∪ βs.toFinset)) :
    endConstraints Γ (LftVarConstraint.openFree (βs.map some) C) =
      endConstraints Γ₂ (LftVarConstraint.openFree (βs.map some) C) := by
  simp only [endConstraints]
  refine List.map_congr_left fun c hc => ?_
  have hmem : ∀ x, (c.shorter = some x ∨ c.longer = some x) →
      x ∈ LftVarConstraint.lifetimes C ∪ βs.toFinset := fun x hx => by
    rcases LftVarConstraint.mem_openFree hc hx with h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h')
  rw [h.endLft (fun x hx => hmem x (Or.inl hx)), h.endLft (fun x hx => hmem x (Or.inr hx))]

/-- **Lifetime ending only depends on the liveness of the lifetimes of the
    ended type.** -/
theorem Value.EndLifetimes.congr_agree {D : DeclCtx} :
    ∀ (τ : Value) {Γ Γ₂ : LftCtx} {τ' : Value}, τ.EndLifetimes D Γ τ' →
      Γ.AgreeOn Γ₂ τ.allLifetimes → τ.EndLifetimes D Γ₂ τ' := by
  intro τ
  induction hsz : τ.size using Nat.strong_induction_on generalizing τ with
  | _ m ih =>
    have IH : ∀ τ₁ : Value, τ₁.size < τ.size → ∀ {Γ Γ₂ : LftCtx} {τ' : Value},
        τ₁.EndLifetimes D Γ τ' → Γ.AgreeOn Γ₂ τ₁.allLifetimes → τ₁.EndLifetimes D Γ₂ τ' :=
      fun τ₁ h => ih τ₁.size (hsz ▸ h) τ₁ rfl
    intro Γ Γ₂ τ' h hag
    cases h with
    | lit h₀ h₁ => exact .lit h₀ h₁
    | var h₀ h₁ => exact .var h₀ h₁
    | symbolic h₀ h₁ => exact .symbolic h₀ h₁
    | bot h₀ h₁ hc => exact .bot h₀ h₁ hc
    | @tuple _ _ _ τs τs' h₀ h₁ hlen hends =>
      subst h₀
      refine .tuple rfl h₁ hlen fun i hi => IH _ ?_ (hends i hi) (hag.mono ?_)
      · have := Values.size_lt_of_mem (List.getElem_mem hi)
        simp only [Value.size]; omega
      · intro x hx
        simp only [Value.allLifetimes]
        exact Values.mem_foldl_allLifetimes (List.getElem_mem hi) hx
    | @adt _ _ _ T αs αs' τs τs' h₀ h₁ hlenα hαs hlen hends =>
      subst h₀
      refine .adt rfl h₁ hlenα (fun i hi => ?_) hlen fun j hj => IH _ ?_ (hends j hj) (hag.mono ?_)
      · rw [hαs i hi]
        refine hag.endLft fun x hx => ?_
        simp only [Value.allLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        refine Or.inl ⟨LftVar.ofOpt αs[i], List.mem_map_of_mem (List.getElem_mem hi), ?_⟩
        simp [hx, LftVar.ofOpt, LftVar.toFree?]
      · have := Values.size_lt_of_mem (List.getElem_mem hj)
        simp only [Value.size]; omega
      · intro x hx
        simp only [Value.allLifetimes]
        exact Finset.mem_union_right _ (Values.mem_foldl_allLifetimes (List.getElem_mem hj) hx)
    | @cons _ _ _ T n τs τs' υs υs' h₀ h₁ hlenτ hτ hlenυ hends =>
      subst h₀
      refine .cons rfl h₁ hlenτ hτ hlenυ fun k hk => IH _ ?_ (hends k hk) (hag.mono ?_)
      · have := Values.size_lt_of_mem (List.getElem_mem hk)
        simp only [Value.size]; omega
      · intro x hx
        simp only [Value.allLifetimes]
        exact Finset.mem_union_right _ (Values.mem_foldl_allLifetimes (List.getElem_mem hk) hx)
    | @mutBorrowDead _ _ _ α τ_p τ_c _ _ h₀ h₁ hd hp hc =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutBorrow (↑α : Option LftVar) τ_p τ_c).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutBorrowDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ hp (hag.mono ?_))
        (IH _ ?_ hc (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @mutBorrowLive _ _ _ α τ_p τ_c _ _ h₀ h₁ hl hp hc =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutBorrow (↑α : Option LftVar) τ_p τ_c).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutBorrowLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ hp (hag.mono ?_))
        (IH _ ?_ hc (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @shrBorrowDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrBorrow (↑α : Option LftVar) τ₀).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrBorrowDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @shrBorrowLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrBorrow (↑α : Option LftVar) τ₀).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrBorrowLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @mutLoanDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutLoan (↑α : Option LftVar) τ₀).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutLoanDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @mutLoanLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutLoan (↑α : Option LftVar) τ₀).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutLoanLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @shrLoanDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrLoan (↑α : Option LftVar) τ₀).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrLoanDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @shrLoanLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrLoan (↑α : Option LftVar) τ₀).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrLoanLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @resBorrow _ _ _ τ_p _ τ_f _ α _ β _ h₀ h₁ hα hβ hp hf =>
      subst h₀ hα hβ
      have hSα : ∀ x, α = some x →
          x ∈ (Value.resBorrow (↑α : Option LftVar) τ_p (↑β : Option LftVar) τ_f).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      have hSβ : ∀ x, β = some x →
          x ∈ (Value.resBorrow (↑α : Option LftVar) τ_p (↑β : Option LftVar) τ_f).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      refine .resBorrow rfl (by rw [h₁, hag.endLft hSα, hag.endLft hSβ]) rfl rfl
        (IH _ ?_ hp (hag.mono ?_)) (IH _ ?_ hf (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @resLoan _ _ _ τ_p _ τ_c _ τ_f _ α _ β _ h₀ h₁ hα hβ hp hc hf =>
      subst h₀ hα hβ
      have hSα : ∀ x, α = some x →
          x ∈ (Value.resLoan (↑α : Option LftVar) τ_p τ_c (↑β : Option LftVar) τ_f).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      have hSβ : ∀ x, β = some x →
          x ∈ (Value.resLoan (↑α : Option LftVar) τ_p τ_c (↑β : Option LftVar) τ_f).allLifetimes :=
        fun x hx => by simp [Value.allLifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      refine .resLoan rfl (by rw [h₁, hag.endLft hSα, hag.endLft hSβ]) rfl rfl
        (IH _ ?_ hp (hag.mono ?_)) (IH _ ?_ hc (hag.mono ?_)) (IH _ ?_ hf (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @box _ _ _ τ₀ _ h₀ h₁ he =>
      subst h₀
      refine .box rfl h₁ (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simpa [Value.allLifetimes] using hx
    | @ifThenElse _ _ _ τ₀ τ₁ _ _ s h₀ h₁ he₀ he₁ =>
      subst h₀
      refine .ifThenElse rfl h₁ (IH _ ?_ he₀ (hag.mono ?_)) (IH _ ?_ he₁ (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.allLifetimes, hx]
    | @fnPtr _ _ _ _ τ₀ _ _ n C _ τs _ _ βs₀ h₀ h₁ hfr₀ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC hC' =>
      subst h₀
      have hfull := Value.EndLifetimes.fnPtr rfl h₁ hfr₀ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC hC'
      obtain ⟨γs, hγ⟩ := Fresh.exists
        (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes ∪ τ'.allLifetimes ∪ Γ₂.lifetimes) n
      obtain ⟨τs'', τ''₀, hlen₂, hends₂, hend₂, hC₂, hout⟩ :=
        Value.EndLifetimes.fnPtr_at hfull (hγ.mono Finset.subset_union_left)
      have hag' : (Γ.addLives γs).AgreeOn (Γ₂.addLives γs)
          ((Value.fnPtr n C τs τ₀).allLifetimes ∪ γs.toFinset) := hag.addLives γs
      obtain ⟨hCv, hτsv, hτv⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs) (τ := τ₀)
      have hopen : ∀ υ : Value, (∀ x ∈ υ.allLifetimes, x ∈ (Value.fnPtr n C τs τ₀).allLifetimes) →
          (Γ.addLives γs).AgreeOn (Γ₂.addLives γs) (υ.openBody (γs.map some)).allLifetimes :=
        fun υ hυ => hag'.mono fun x hx => by
          rcases Value.mem_allLifetimes_openBody hx with hx | hx
          · exact Finset.mem_union_left _ (hυ x hx)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
      rw [hout, hag'.mono (S' := LftVarConstraint.lifetimes C ∪ γs.toFinset)
        (Finset.union_subset_union (fun x hx => hCv x hx) (Finset.Subset.refl _))
        |>.endConstraints_openFree]
      refine .fnPtr rfl rfl (hγ.mono (fun x hx => ?_)) rfl hlen₂ (by simpa using hlen₂)
        (fun k hk => IH _ ?_ (hends₂ k hk) (hopen _ (hτsv _ (List.getElem_mem hk))))
        (fun k hk => by simp) (IH _ ?_ hend₂ (hopen _ hτv)) rfl hC₂ rfl
      · simp only [Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inr hx))
      · have := Values.size_lt_of_mem (List.getElem_mem hk)
        simp only [Value.size, Value.size_openLft, Value.openBody]; omega
      · simp only [Value.size, Value.size_openLft, Value.openBody]; omega

/-- Lifetime ending only depends on the liveness of the lifetimes of the ended type
    outside its layout annotations (`lifetimes_nl`): a bottom's annotation is ended up to
    compatibility, and the type arguments of an unfolded constructor are only compared. -/
theorem Value.EndLifetimes.congr_agree_nl {D : DeclCtx} :
    ∀ (τ : Value) {Γ Γ₂ : LftCtx} {τ' : Value}, τ.EndLifetimes D Γ τ' →
      Γ.AgreeOn Γ₂ τ.lifetimes → τ.EndLifetimes D Γ₂ τ' := by
  intro τ
  induction hsz : τ.size using Nat.strong_induction_on generalizing τ with
  | _ m ih =>
    have IH : ∀ τ₁ : Value, τ₁.size < τ.size → ∀ {Γ Γ₂ : LftCtx} {τ' : Value},
        τ₁.EndLifetimes D Γ τ' → Γ.AgreeOn Γ₂ τ₁.lifetimes → τ₁.EndLifetimes D Γ₂ τ' :=
      fun τ₁ h => ih τ₁.size (hsz ▸ h) τ₁ rfl
    intro Γ Γ₂ τ' h hag
    cases h with
    | lit h₀ h₁ => exact .lit h₀ h₁
    | var h₀ h₁ => exact .var h₀ h₁
    | symbolic h₀ h₁ => exact .symbolic h₀ h₁
    | bot h₀ h₁ hc => exact .bot h₀ h₁ hc
    | @tuple _ _ _ τs τs' h₀ h₁ hlen hends =>
      subst h₀
      refine .tuple rfl h₁ hlen fun i hi => IH _ ?_ (hends i hi) (hag.mono ?_)
      · have := Values.size_lt_of_mem (List.getElem_mem hi)
        simp only [Value.size]; omega
      · intro x hx
        simp only [Value.lifetimes]
        exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hi, hx⟩)
    | @adt _ _ _ T αs αs' τs τs' h₀ h₁ hlenα hαs hlen hends =>
      subst h₀
      refine .adt rfl h₁ hlenα (fun i hi => ?_) hlen fun j hj => IH _ ?_ (hends j hj) (hag.mono ?_)
      · rw [hαs i hi]
        refine hag.endLft fun x hx => ?_
        simp only [Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        refine Or.inl ⟨LftVar.ofOpt αs[i], List.mem_map_of_mem (List.getElem_mem hi), ?_⟩
        simp [hx, LftVar.ofOpt, LftVar.toFree?]
      · have := Values.size_lt_of_mem (List.getElem_mem hj)
        simp only [Value.size]; omega
      · intro x hx
        simp only [Value.lifetimes]
        exact Finset.mem_union_right _
          (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hj, hx⟩))
    | @cons _ _ _ T n τs τs' υs υs' h₀ h₁ hlenτ hτ hlenυ hends =>
      subst h₀
      refine .cons rfl h₁ hlenτ hτ hlenυ fun k hk => IH _ ?_ (hends k hk) (hag.mono ?_)
      · have := Values.size_lt_of_mem (List.getElem_mem hk)
        simp only [Value.size]; omega
      · intro x hx
        simp only [Value.lifetimes]
        exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hk, hx⟩)
    | @mutBorrowDead _ _ _ α τ_p τ_c _ _ h₀ h₁ hd hp hc =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutBorrow (↑α : Option LftVar) τ_p τ_c).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutBorrowDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ hp (hag.mono ?_))
        (IH _ ?_ hc (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @mutBorrowLive _ _ _ α τ_p τ_c _ _ h₀ h₁ hl hp hc =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutBorrow (↑α : Option LftVar) τ_p τ_c).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutBorrowLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ hp (hag.mono ?_))
        (IH _ ?_ hc (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @shrBorrowDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrBorrow (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrBorrowDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @shrBorrowLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrBorrow (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrBorrowLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @mutLoanDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutLoanDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @mutLoanLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.mutLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutLoanLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @shrLoanDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrLoanDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @shrLoanLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Value.shrLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrLoanLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @resBorrow _ _ _ τ_p _ τ_f _ α _ β _ h₀ h₁ hα hβ hp hf =>
      subst h₀ hα hβ
      have hSα : ∀ x, α = some x →
          x ∈ (Value.resBorrow (↑α : Option LftVar) τ_p (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      have hSβ : ∀ x, β = some x →
          x ∈ (Value.resBorrow (↑α : Option LftVar) τ_p (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      refine .resBorrow rfl (by rw [h₁, hag.endLft hSα, hag.endLft hSβ]) rfl rfl
        (IH _ ?_ hp (hag.mono ?_)) (IH _ ?_ hf (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @resLoan _ _ _ τ_p _ τ_c _ τ_f _ α _ β _ h₀ h₁ hα hβ hp hc hf =>
      subst h₀ hα hβ
      have hSα : ∀ x, α = some x →
          x ∈ (Value.resLoan (↑α : Option LftVar) τ_p τ_c (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      have hSβ : ∀ x, β = some x →
          x ∈ (Value.resLoan (↑α : Option LftVar) τ_p τ_c (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Value.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      refine .resLoan rfl (by rw [h₁, hag.endLft hSα, hag.endLft hSβ]) rfl rfl
        (IH _ ?_ hp (hag.mono ?_)) (IH _ ?_ hc (hag.mono ?_)) (IH _ ?_ hf (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @box _ _ _ τ₀ _ h₀ h₁ he =>
      subst h₀
      refine .box rfl h₁ (IH _ ?_ he (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simpa [Value.lifetimes] using hx
    | @ifThenElse _ _ _ τ₀ τ₁ _ _ s h₀ h₁ he₀ he₁ =>
      subst h₀
      refine .ifThenElse rfl h₁ (IH _ ?_ he₀ (hag.mono ?_)) (IH _ ?_ he₁ (hag.mono ?_))
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
      · simp only [Value.size]; omega
      · intro x hx; simp [Value.lifetimes, hx]
    | @fnPtr _ _ _ _ τ₀ _ _ n C _ τs _ _ βs₀ h₀ h₁ hfr₀ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC hC' =>
      subst h₀
      have hfull := Value.EndLifetimes.fnPtr rfl h₁ hfr₀ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC hC'
      obtain ⟨γs, hγ⟩ := Fresh.exists
        (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes ∪ τ'.allLifetimes ∪ Γ₂.lifetimes) n
      obtain ⟨τs'', τ''₀, hlen₂, hends₂, hend₂, hC₂, hout⟩ :=
        Value.EndLifetimes.fnPtr_at hfull (hγ.mono Finset.subset_union_left)
      have hag' : (Γ.addLives γs).AgreeOn (Γ₂.addLives γs)
          ((Value.fnPtr n C τs τ₀).lifetimes ∪ γs.toFinset) := hag.addLives γs
      have hCv : ∀ x ∈ LftVarConstraint.lifetimes C, x ∈ (Value.fnPtr n C τs τ₀).lifetimes :=
        fun x hx => by simp only [Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
      have hτsv : ∀ υ ∈ τs, ∀ x ∈ υ.lifetimes, x ∈ (Value.fnPtr n C τs τ₀).lifetimes :=
        fun υ hυ x hx => by
          simp only [Value.lifetimes, Finset.mem_union]
          exact Or.inl (Or.inr (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨υ, hυ, hx⟩)))
      have hτv : ∀ x ∈ τ₀.lifetimes, x ∈ (Value.fnPtr n C τs τ₀).lifetimes :=
        fun x hx => by simp only [Value.lifetimes, Finset.mem_union]; exact Or.inr hx
      have hopen : ∀ υ : Value, (∀ x ∈ υ.lifetimes, x ∈ (Value.fnPtr n C τs τ₀).lifetimes) →
          (Γ.addLives γs).AgreeOn (Γ₂.addLives γs) (υ.openBody (γs.map some)).lifetimes :=
        fun υ hυ => hag'.mono fun x hx => by
          rcases (Value.mem_lifetimes_openLft γs υ 0 x).2 hx with hx | hx
          · exact Finset.mem_union_left _ (hυ x hx)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
      rw [hout, hag'.mono (S' := LftVarConstraint.lifetimes C ∪ γs.toFinset)
        (Finset.union_subset_union (fun x hx => hCv x hx) (Finset.Subset.refl _))
        |>.endConstraints_openFree]
      refine .fnPtr rfl rfl (hγ.mono (fun x hx => ?_)) rfl hlen₂ (by simpa using hlen₂)
        (fun k hk => IH _ ?_ (hends₂ k hk) (hopen _ (hτsv _ (List.getElem_mem hk))))
        (fun k hk => by simp) (IH _ ?_ hend₂ (hopen _ hτv)) rfl hC₂ rfl
      · simp only [Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inr hx))
      · have := Values.size_lt_of_mem (List.getElem_mem hk)
        simp only [Value.size, Value.size_openLft, Value.openBody]; omega
      · simp only [Value.size, Value.size_openLft, Value.openBody]; omega

/-- Lifetime ending survives adding live lifetimes that do not occur in the
    ended type. -/
theorem Value.EndLifetimes.addLives_fresh {D : DeclCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.EndLifetimes D Γ τ') {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ τ.allLifetimes) :
    τ.EndLifetimes D (Γ.addLives βs) τ' :=
  Value.EndLifetimes.congr_agree τ h fun x hx => by
    rw [LftCtx.addLives_live]
    simp only [Finset.mem_union, List.mem_toFinset]
    exact ⟨Or.inl, fun h' => h'.resolve_right fun hxβ => hβ x hxβ hx⟩

end BorrowCheck.BC

end
