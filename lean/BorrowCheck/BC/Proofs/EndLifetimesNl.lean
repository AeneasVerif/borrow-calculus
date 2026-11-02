/-
  BorrowCheck.BC.Proofs.EndLifetimesNl — lifetime ending only removes lifetimes:
  every lifetime `lifetimes_nl` of an ended type that is live in the ending context
  is a lifetime of the original type (`doc/BC/12-reorganization.typ`, lifetime-ending
  rules `End-*`). Layout annotations are ignored by `lifetimes_nl`, so End-Bottom
  and the constructor type arguments do not matter. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.EndCongr

@[expose] public section

namespace BorrowCheck.BC

/-- Closing only removes free lifetimes. -/
theorem LftVar.toFree?_map_closeLft {k : Nat} {βs : List Lifetime} {x : Option LftVar}
    {z : Lifetime} (h : LftVar.toFree? (x.map (LftVar.closeLft k βs)) = some z) :
    LftVar.toFree? x = some z := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.toFree?] at h
  · cases hi : βs.idxOf? γ with
    | none => simpa [LftVar.closeLft, hi] using h
    | some j => simp [LftVar.closeLft, hi, LftVar.toFree?] at h
  · simp [LftVar.closeLft, LftVar.toFree?] at h

theorem LftVar.mem_freeLifetimes_closeLft {k : Nat} {βs : List Lifetime} {x : Option LftVar}
    {z : Lifetime} (h : z ∈ LftVar.freeLifetimes (x.map (LftVar.closeLft k βs))) :
    z ∈ LftVar.freeLifetimes x := by
  simp only [LftVar.freeLifetimes, List.mem_toFinset, Option.mem_toList] at h ⊢
  exact LftVar.toFree?_map_closeLft h

theorem LftVarConstraint.mem_lifetimes_closeLft {k : Nat} {βs : List Lifetime}
    {C : List LftVarConstraint} {z : Lifetime}
    (h : z ∈ LftVarConstraint.lifetimes (LftVarConstraint.closeLft k βs C)) :
    z ∈ LftVarConstraint.lifetimes C := by
  obtain ⟨c, hc, hz⟩ := LftVarConstraint.mem_lifetimes_iff.mp h
  simp only [LftVarConstraint.closeLft, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  refine LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, ?_⟩
  rcases hz with hz | hz
  · exact Or.inl (LftVar.mem_freeLifetimes_closeLft hz)
  · exact Or.inr (LftVar.mem_freeLifetimes_closeLft hz)

/-- Closing only removes lifetimes. -/
theorem Value.mem_lifetimes_closeLft (βs : List Lifetime) :
    ∀ (τ : Value) (k : Nat) (z : Lifetime), z ∈ (τ.closeLft k βs).lifetimes →
      z ∈ τ.lifetimes := by
  have hlist : ∀ (τs : List Value) (k : Nat),
      (∀ τ ∈ τs, ∀ k (z : Lifetime), z ∈ (τ.closeLft k βs).lifetimes → z ∈ τ.lifetimes) →
      ∀ z, z ∈ (τs.map (Value.closeLft k βs)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
        z ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs k ih z h
    obtain ⟨τ', hτ', hz⟩ := (Values.mem_foldl_lifetimes_iff.mp h).resolve_left
      (Finset.notMem_empty z)
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
    exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, ih τ hτ k z hz⟩)
  intro τ
  induction τ using Value.induct with
  | lit => intro k z h; simp [Value.closeLft, Value.lifetimes] at h
  | var => intro k z h; simp [Value.closeLft, Value.lifetimes] at h
  | symbolic => intro k z h; simp [Value.closeLft, Value.lifetimes] at h
  | bot => intro k z h; simp [Value.closeLft, Value.lifetimes] at h
  | tuple τs ih =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes] at h ⊢
      exact hlist τs k ih z h
  | box τ ih =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes] at h ⊢
      exact ih k z h
  | mutBorrow x p c ihp ihc =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (LftVar.mem_freeLifetimes_closeLft h))
      · exact Or.inl (Or.inr (ihp k z h))
      · exact Or.inr (ihc k z h)
  | shrBorrow x τ ih =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (LftVar.mem_freeLifetimes_closeLft h)
      · exact Or.inr (ih k z h)
  | mutLoan x τ ih =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (LftVar.mem_freeLifetimes_closeLft h)
      · exact Or.inr (ih k z h)
  | shrLoan x τ ih =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (LftVar.mem_freeLifetimes_closeLft h)
      · exact Or.inr (ih k z h)
  | resBorrow x p y f ihp ihf =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (LftVar.mem_freeLifetimes_closeLft h)))
      · exact Or.inl (Or.inl (Or.inr (ihp k z h)))
      · exact Or.inl (Or.inr (LftVar.mem_freeLifetimes_closeLft h))
      · exact Or.inr (ihf k z h)
  | resLoan x p c y f ihp ihc ihf =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (LftVar.mem_freeLifetimes_closeLft h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp k z h))))
      · exact Or.inl (Or.inl (Or.inr (ihc k z h)))
      · exact Or.inl (Or.inr (LftVar.mem_freeLifetimes_closeLft h))
      · exact Or.inr (ihf k z h)
  | adt T αs τs ih =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · left
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Option.mem_toList] at h ⊢
        obtain ⟨_, ⟨x, hx, rfl⟩, hz⟩ := h
        exact ⟨x, hx, LftVar.toFree?_map_closeLft hz⟩
      · exact Or.inr (hlist τs k ih z h)
  | cons T n τs υs _ ihυ =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes] at h ⊢
      exact hlist υs k ihυ z h
  | fnPtr n C τs τ ihs ih =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_closeLft h))
      · exact Or.inl (Or.inr (hlist τs (k + 1) ihs z h))
      · exact Or.inr (ih (k + 1) z h)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k z h
      simp only [Value.closeLft, Value.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (ih₀ k z h)
      · exact Or.inr (ih₁ k z h)

theorem LftVar.mem_freeLifetimes_endLft {Γ : LftCtx} {α : Option Lifetime} {z : Lifetime}
    (h : z ∈ LftVar.freeLifetimes ((Γ.endLft α : Option Lifetime) : Option LftVar)) :
    z ∈ LftVar.freeLifetimes ((α : Option Lifetime) : Option LftVar) := by
  unfold LftCtx.endLft at h
  split_ifs at h
  · simp [LftVar.freeLifetimes, LftVar.toFree?] at h
  · exact h

theorem LftVar.mem_freeLifetimes_ofOpt_endLft {Γ : LftCtx} {α : Option Lifetime}
    {z : Lifetime} (h : z ∈ LftVar.freeLifetimes (LftVar.ofOpt (Γ.endLft α))) :
    z ∈ LftVar.freeLifetimes (LftVar.ofOpt α) := by
  unfold LftCtx.endLft at h
  split_ifs at h
  · simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?] at h
  · exact h

private theorem mem_foldl_lifetimes_of_get {τs τs' : List Value} {z : Lifetime}
    (hlen : τs.length = τs'.length)
    (ih : ∀ i (hi : i < τs.length), z ∈ τs'[i].lifetimes → z ∈ τs[i].lifetimes)
    (h : z ∈ τs'.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) :
    z ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  obtain ⟨τ', hτ', hz⟩ := (Values.mem_foldl_lifetimes_iff.mp h).resolve_left
    (Finset.notMem_empty z)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ'
  have hj' : j < τs.length := by omega
  exact Values.mem_foldl_lifetimes_iff.mpr
    (Or.inr ⟨τs[j], List.getElem_mem hj', ih j hj' hz⟩)

/-- **Ending only removes lifetimes**: a lifetime `lifetimes_nl` of an ended type which
    is live in the ending context is a lifetime of the original type. -/
theorem Value.EndLifetimes.mem_lifetimes {D : DeclCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : Value.EndLifetimes D Γ τ τ') :
    ∀ z ∈ Γ.live, z ∈ τ'.lifetimes → z ∈ τ.lifetimes := by
  induction h with
  | lit hτ hτ' => intro z _ hz; subst hτ hτ'; exact hz
  | var hτ hτ' => intro z _ hz; subst hτ hτ'; exact hz
  | symbolic hτ hτ' => intro z _ hz; subst hτ hτ'; exact hz
  | bot hτ hτ' _ => intro z _ hz; subst hτ hτ'; simp [Value.lifetimes] at hz
  | tuple hτ hτ' hlen _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes] at hz ⊢
      exact mem_foldl_lifetimes_of_get hlen (fun i hi => ih i hi z hzl) hz
  | @adt Γ τ τ' T αs αs' τs τs' hτ hτ' hlenα hα hlen _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · left
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Option.mem_toList]
          at hz ⊢
        obtain ⟨_, ⟨a', ha', rfl⟩, hz⟩ := hz
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
        have hj' : j < αs.length := by omega
        refine ⟨_, ⟨_, List.getElem_mem hj', rfl⟩, ?_⟩
        have hm : z ∈ LftVar.freeLifetimes (LftVar.ofOpt _) :=
          List.mem_toFinset.mpr (Option.mem_toList.mpr hz)
        rw [hα j hj'] at hm
        exact Option.mem_toList.mp (List.mem_toFinset.mp (LftVar.mem_freeLifetimes_ofOpt_endLft hm))
      · exact Or.inr (mem_foldl_lifetimes_of_get hlen (fun i hi => ih i hi z hzl) hz)
  | cons hτ hτ' _ _ hlenυ _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes] at hz ⊢
      exact mem_foldl_lifetimes_of_get hlenυ (fun i hi => ih i hi z hzl) hz
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with (hz | hz) | hz
      · simp [LftVar.freeLifetimes, LftVar.toFree?] at hz
      · exact Or.inl (Or.inr (ihp z hzl hz))
      · exact Or.inr (ihc z hzl hz)
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr (ihp z hzl hz))
      · exact Or.inr (ihc z hzl hz)
  | shrBorrowDead hτ hτ' _ _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · simp [LftVar.freeLifetimes, LftVar.toFree?] at hz
      · exact Or.inr (ih z hzl hz)
  | shrBorrowLive hτ hτ' _ _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (ih z hzl hz)
  | mutLoanDead hτ hτ' _ _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · simp [LftVar.freeLifetimes, LftVar.toFree?] at hz
      · exact Or.inr (ih z hzl hz)
  | mutLoanLive hτ hτ' _ _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (ih z hzl hz)
  | shrLoanDead hτ hτ' _ _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · simp [LftVar.freeLifetimes, LftVar.toFree?] at hz
      · exact Or.inr (ih z hzl hz)
  | shrLoanLive hτ hτ' _ _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (ih z hzl hz)
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      intro z hzl hz
      subst hτ hτ' hα hβ
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with ((hz | hz) | hz) | hz
      · exact Or.inl (Or.inl (Or.inl (LftVar.mem_freeLifetimes_endLft hz)))
      · exact Or.inl (Or.inl (Or.inr (ihp z hzl hz)))
      · exact Or.inl (Or.inr (LftVar.mem_freeLifetimes_endLft hz))
      · exact Or.inr (ihf z hzl hz)
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      intro z hzl hz
      subst hτ hτ' hα hβ
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with (((hz | hz) | hz) | hz) | hz
      · exact Or.inl (Or.inl (Or.inl (Or.inl (LftVar.mem_freeLifetimes_endLft hz))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp z hzl hz))))
      · exact Or.inl (Or.inl (Or.inr (ihc z hzl hz)))
      · exact Or.inl (Or.inr (LftVar.mem_freeLifetimes_endLft hz))
      · exact Or.inr (ihf z hzl hz)
  | box hτ hτ' _ ih =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes] at hz ⊢
      exact ih z hzl hz
  | ifThenElse hτ hτ' _ _ ih₀ ih₁ =>
      intro z hzl hz
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl (ih₀ z hzl hz)
      · exact Or.inr (ih₁ z hzl hz)
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfresh hΓ' hlen hlen' _ hclose _
      hclose₀ _ hC' ihs ih₀ =>
      intro z hzl hz
      have hzβ : z ∉ βs := by
        intro hzβ
        have hm : z ∈ βs.toFinset ∩ (Γ.lifetimes ∪ τ.allLifetimes) :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzβ,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hzl))⟩
        rw [hfresh.2.2] at hm
        exact Finset.notMem_empty z hm
      have hzl' : z ∈ Γ'.live := by
        rw [hΓ', LftCtx.addLives_live]
        exact Finset.mem_union_left _ hzl
      have hopen : ∀ (σ : Value), z ∈ (σ.openBody (βs.map some)).lifetimes → z ∈ σ.lifetimes :=
        fun σ hσ => ((Value.mem_lifetimes_openLft βs σ 0 z).2 hσ).resolve_right hzβ
      subst hτ hτ'
      simp only [Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with (hz | hz) | hz
      · left; left
        rw [hC'] at hz
        have hz₁ := LftVarConstraint.mem_lifetimes_closeLft hz
        obtain ⟨c, hc, hzc⟩ := LftVarConstraint.mem_lifetimes_iff.mp hz₁
        simp only [endConstraints, List.map_map, List.mem_map, Function.comp_apply] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        have hfree : ∀ a : Option Lifetime,
            z ∈ LftVar.freeLifetimes (LftVar.ofOpt (Γ'.endLft a)) → a = some z := by
          intro a ha
          have ha' := LftVar.mem_freeLifetimes_ofOpt_endLft ha
          rcases a with _ | a
          · simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?] at ha'
          · simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?] at ha'
            rw [ha']
        rcases hzc with hzc | hzc
        · exact (LftVarConstraint.mem_openFree hc₀ (Or.inl (hfree _ hzc))).resolve_right hzβ
        · exact (LftVarConstraint.mem_openFree hc₀ (Or.inr (hfree _ hzc))).resolve_right hzβ
      · left; right
        refine mem_foldl_lifetimes_of_get hlen' (fun i hi hzi => ?_) hz
        rw [hclose i hi] at hzi
        exact hopen _ (ihs i hi z hzl' (Value.mem_lifetimes_closeLft βs _ 0 z hzi))
      · right
        rw [hclose₀] at hz
        exact hopen _ (ih₀ z hzl' (Value.mem_lifetimes_closeLft βs _ 0 z hz))

end BorrowCheck.BC

end
