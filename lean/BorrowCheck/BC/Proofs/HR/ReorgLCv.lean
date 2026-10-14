/-
  BorrowCheck.BC.Proofs.HR.ReorgLCv — local closedness outside the layout
  annotations (`Value.LCv`) is preserved by lifetime ending and lifetime
  renaming.
-/
module

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Reorganization

@[expose] public section

namespace BorrowCheck.BC

theorem LftVar.LC_map_rename {A : List Nat} {σ : Lifetime → Lifetime}
    {α : Option LftVar} (h : LftVar.LC A α) :
    LftVar.LC A (α.map (LftVar.rename σ)) := by
  rcases α with _ | ⟨α | b⟩
  · trivial
  · trivial
  · exact h

private theorem lcv_get {A : List Nat} {τs : List Value} (h : Values.LCv A τs)
    {i : Nat} (hi : i < τs.length) : τs[i].LCv A :=
  Values.LCv_iff.mp h _ (List.getElem_mem hi)

private theorem lcv_of_get {A : List Nat} {τs τs' : List Value}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs'[i].LCv A) : Values.LCv A τs' := by
  refine Values.LCv_iff.mpr fun τ hτ => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  exact h i (by omega)

/-- Ending lifetimes keeps a value locally closed outside its layout
    annotations. -/
theorem Value.EndLifetimes.LCv {D : DeclCtx} {Γ : LftCtx} :
    ∀ {τ τ' : Value} {A : List Nat}, τ.EndLifetimes D Γ τ' → τ.LCv A → τ'.LCv A := by
  intro τ τ' A hend hlc
  induction hend generalizing A with
  | symbolic he he' => subst_vars; trivial
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst_vars
      exact ⟨ih₀ hlc.1, ih₁ hlc.2⟩
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst_vars
      exact ⟨LftVar.LC_endLifetime hlc.1, ihp hlc.2.1, ihc hlc.2.2.1,
        LftVar.LC_endLifetime hlc.2.2.2.1, ihf hlc.2.2.2.2⟩
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst_vars
      exact ⟨LftVar.LC_endLifetime hlc.1, ihp hlc.2.1,
        LftVar.LC_endLifetime hlc.2.2.1, ihf hlc.2.2.2⟩
  | lit hτ hτ' => subst_vars; trivial
  | var hτ hτ' => subst_vars; trivial
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      exact lcv_of_get hlen fun i hi => ih i hi (lcv_get hlc hi)
  | mutBorrowDead hτ hτ' hmem hp hc ihp ihc =>
      subst_vars
      exact ⟨trivial, ihp hlc.2.1, ihc hlc.2.2⟩
  | mutBorrowLive hτ hτ' hnot hp hc ihp ihc =>
      subst_vars
      exact ⟨hlc.1, ihp hlc.2.1, ihc hlc.2.2⟩
  | shrBorrowDead hτ hτ' hmem hinner ih
  | mutLoanDead hτ hτ' hmem hinner ih
  | shrLoanDead hτ hτ' hmem hinner ih =>
      subst_vars
      exact ⟨trivial, ih hlc.2⟩
  | shrBorrowLive hτ hτ' hnot hinner ih
  | mutLoanLive hτ hτ' hnot hinner ih
  | shrLoanLive hτ hτ' hnot hinner ih =>
      subst_vars
      exact ⟨hlc.1, ih hlc.2⟩
  | box hτ hτ' hinner ih =>
      subst_vars
      exact ih hlc
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      refine ⟨fun α hα => ?_, lcv_of_get hlen fun j hj => ih j hj (lcv_get hlc.2 hj)⟩
      obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
      exact LftVar.LC_endLifetime (Γ := Γ) (hlc.1 α₀ hα₀)
  | cons hτ hτ' hlenτ hcompat hlenυ hendsυ ihυ =>
      subst_vars
      exact lcv_of_get hlenυ fun k hk => ihυ k hk (lcv_get hlc hk)
  | bot hτ hτ' => subst_vars; trivial
  | fnPtr hτ hτ' hlen hends hend ihs ih =>
      subst_vars
      exact ⟨endConstraints_LC hlc.1, lcv_of_get hlen fun k hk => ihs k hk (lcv_get hlc.2.1 hk),
        ih hlc.2.2⟩

/-- Renaming the free lifetimes keeps a value locally closed outside its layout
    annotations. -/
theorem Value.LCv_substLifetimes' (σ : Lifetime → Lifetime) (τ : Value) :
    ∀ (A : List Nat), τ.LCv A → (τ.substLifetimes σ).LCv A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv A → (τ.substLifetimes σ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Values.LCv A τs →
      Values.LCv A (τs.map (Value.substLifetimes σ)))
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.substLifetimes, Value.LCv]
  case tuple => intro τs ih A h; simp only [Value.substLifetimes, Value.LCv] at h ⊢; exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.substLifetimes, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.substLifetimes, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ih A h.2⟩
  case box => intro τ ih A h; simp only [Value.substLifetimes, Value.LCv] at h ⊢; exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.substLifetimes, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ihp A h.2.1, LftVar.LC_map_rename h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.substLifetimes, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ihp A h.2.1, ihq A h.2.2.1, LftVar.LC_map_rename h.2.2.2.1,
      ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.substLifetimes, Value.LCv] at h ⊢
    refine ⟨fun α hα => ?_, ih A h.2⟩
    obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
    exact LftVar.LC_map_rename (h.1 α₀ hα₀)
  case cons => intro T m τs υs _ ihυ A h; simp only [Value.substLifetimes, Value.LCv] at h ⊢; exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.substLifetimes, Value.LCv] at h ⊢
    refine ⟨fun c hc => ?_, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact ⟨LftVar.LC_map_rename (h.1 c₀ hc₀).1, LftVar.LC_map_rename (h.1 c₀ hc₀).2⟩
  case ifThenElse => intro s τ₀ τ₁ ih₀ ih₁ A h; simp only [Value.substLifetimes, Value.LCv] at h ⊢; exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons => intro τ τs ih ihs A h; exact ⟨ih A h.1, ihs A h.2⟩

theorem Value.LCv_substLifetimes (σ : Lifetime → Lifetime) {τ : Value} {A : List Nat}
    (h : τ.LCv A) : (τ.substLifetimes σ).LCv A :=
  Value.LCv_substLifetimes' σ τ A h

/-- Expanding a symbol preserves local closedness outside the layout
    annotations. -/
theorem Value.LCv_expand' (gs : SymbolId) (gb : Bool) (v : Value) :
    ∀ (A : List Nat), v.LCv A → (v.expand gs gb).LCv A := by
  apply Value.rec
    (motive_1 := fun v => ∀ (A : List Nat), v.LCv A → (v.expand gs gb).LCv A)
    (motive_2 := fun vs => ∀ (A : List Nat), Values.LCv A vs →
      Values.LCv A (vs.map (Value.expand gs gb)))
    (t := v)
  case lit | var | symbolic | bot =>
    intros
    simp only [Value.expand, Value.LCv]
  case tuple =>
    intro vs ih A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case mutLoan =>
    intro α v ih A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case shrLoan =>
    intro α v ih A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ihp _ h.2.1, h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2.1, h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case box =>
    intro v ih A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ih _ h
  case adt =>
    intro T αs vs ih A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs _ ihv A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ihv _ h
  case fnPtr =>
    intro n C τs τ ihs ih A h
    rw [Value.LCv] at h
    rw [Value.expand, Value.LCv]
    exact ⟨h.1, ihs _ h.2.1, ih _ h.2.2⟩
  case ifThenElse =>
    intro s a b iha ihb A h
    rw [Value.LCv] at h
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using ihb _ h.2
      | true => simpa only [Value.expand, ↓reduceIte] using iha _ h.1
    · simp only [Value.expand, hs, ↓reduceIte, Value.LCv]
      exact ⟨iha _ h.1, ihb _ h.2⟩
  case nil =>
    intro A h
    exact h
  case cons =>
    intro v vs ih iht A h
    rw [Values.LCv] at h
    rw [List.map_cons, Values.LCv]
    exact ⟨ih _ h.1, iht _ h.2⟩

theorem Value.LCv.expand (gs : SymbolId) (gb : Bool) {A : List Nat} {v : Value}
    (hv : v.LCv A) : (v.expand gs gb).LCv A :=
  Value.LCv_expand' gs gb v A hv

end BorrowCheck.BC

end
