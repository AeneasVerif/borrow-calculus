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
    {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.ClosedIn A (α.map (LftVar.rename σ)) := by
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

/-- Opening keeps a lifetime closed under the same binders. -/
theorem LftVar.closedIn_bind_openLft {B : List Nat} {x : Option LftVar} (h : LftVar.ClosedIn B x)
    (k : Nat) (bs : List (Option Lifetime)) : LftVar.ClosedIn B (x.bind (LftVar.openLft k bs)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [Option.bind_some, LftVar.openLft]
    by_cases hd : d = k
    · rw [if_pos hd]
      cases hb : bs[i]? with
      | none => exact h
      | some β =>
          cases β with
          | none => trivial
          | some β => trivial
    · rw [if_neg hd]; exact h

theorem LftVar.closedIn_map_closeLft {B : List Nat} {x : Option LftVar} (h : LftVar.ClosedIn B x)
    {k : Nat} {βs : List Lifetime} (hk : B[k]? = some βs.length) :
    LftVar.ClosedIn B (x.map (LftVar.closeLft k βs)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · trivial
  · simp only [Option.map_some, LftVar.closeLft]
    cases hi : βs.idxOf? γ with
    | none => trivial
    | some i =>
        obtain ⟨hlt, -, -⟩ := List.idxOf?_eq_some_iff.mp hi
        simp [LftVar.ClosedIn, hk, hlt]
  · exact h

theorem Value.LCv_openLft_any (τ : Value) :
    ∀ (B : List Nat) (k : Nat) (bs : List (Option Lifetime)), τ.LCv B →
      (τ.openLft k bs).LCv B := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ (B : List Nat) (k : Nat)
      (bs : List (Option Lifetime)), τ.LCv B → (τ.openLft k bs).LCv B) →
      ∀ (B : List Nat) (k : Nat) (bs : List (Option Lifetime)), Values.LCv B τs →
        Values.LCv B (τs.map (Value.openLft k bs)) := by
    intro τs ih B k bs h
    rw [Values.LCv_iff] at h ⊢
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ih u hu B k bs (h u hu)
  induction τ using Value.induct with
  | lit | var | symbolic => intro B k bs _; simp only [Value.openLft, Value.LCv]
  | bot v _ => intro B k bs _; simp only [Value.openLft, Value.LCv]
  | tuple vs ih =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact hlist vs ih B k bs h
  | mutBorrow α p c ihp ihc =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ihp B k bs h.2.1, ihc B k bs h.2.2⟩
  | shrBorrow α v ih =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ih B k bs h.2⟩
  | mutLoan α v ih =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ih B k bs h.2⟩
  | shrLoan α v ih =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ih B k bs h.2⟩
  | resBorrow α p β f ihp ihf =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ihp B k bs h.2.1,
        LftVar.closedIn_bind_openLft h.2.2.1 k bs, ihf B k bs h.2.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ihp B k bs h.2.1, ihc B k bs h.2.2.1,
        LftVar.closedIn_bind_openLft h.2.2.2.1 k bs, ihf B k bs h.2.2.2.2⟩
  | box v ih =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ih B k bs h
  | adt T αs vs ih =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv, List.mem_map] at h ⊢
      refine ⟨?_, hlist vs ih B k bs h.2⟩
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.closedIn_bind_openLft (h.1 a ha) k bs
  | cons T n ts vs _ ihv =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact hlist vs ihv B k bs h
  | fnPtr n C τs τ ihs ih =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv, LftVarConstraint.openLft, List.mem_map] at h ⊢
      refine ⟨?_, hlist τs ihs (n :: B) (k + 1) bs h.2.1, ih (n :: B) (k + 1) bs h.2.2⟩
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨LftVar.closedIn_bind_openLft (h.1 c hc).1 (k + 1) bs,
        LftVar.closedIn_bind_openLft (h.1 c hc).2 (k + 1) bs⟩
  | ifThenElse s a b iha ihb =>
      intro B k bs h
      simp only [Value.openLft, Value.LCv] at h ⊢
      exact ⟨iha B k bs h.1, ihb B k bs h.2⟩

theorem Value.LCv_closeLft_any (βs : List Lifetime) (τ : Value) :
    ∀ (B : List Nat) (k : Nat), B[k]? = some βs.length → τ.LCv B →
      (τ.closeLft k βs).LCv B := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ (B : List Nat) (k : Nat),
      B[k]? = some βs.length → τ.LCv B → (τ.closeLft k βs).LCv B) →
      ∀ (B : List Nat) (k : Nat), B[k]? = some βs.length → Values.LCv B τs →
        Values.LCv B (τs.map (Value.closeLft k βs)) := by
    intro τs ih B k hk h
    rw [Values.LCv_iff] at h ⊢
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ih u hu B k hk (h u hu)
  induction τ using Value.induct with
  | lit | var | symbolic => intro B k _ _; simp only [Value.closeLft, Value.LCv]
  | bot v _ => intro B k _ _; simp only [Value.closeLft, Value.LCv]
  | tuple vs ih =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact hlist vs ih B k hk h
  | mutBorrow α p c ihp ihc =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ihp B k hk h.2.1, ihc B k hk h.2.2⟩
  | shrBorrow α v ih =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ih B k hk h.2⟩
  | mutLoan α v ih =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ih B k hk h.2⟩
  | shrLoan α v ih =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ih B k hk h.2⟩
  | resBorrow α p β f ihp ihf =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ihp B k hk h.2.1,
        LftVar.closedIn_map_closeLft h.2.2.1 hk, ihf B k hk h.2.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ihp B k hk h.2.1, ihc B k hk h.2.2.1,
        LftVar.closedIn_map_closeLft h.2.2.2.1 hk, ihf B k hk h.2.2.2.2⟩
  | box v ih =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ih B k hk h
  | adt T αs vs ih =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv, List.mem_map] at h ⊢
      refine ⟨?_, hlist vs ih B k hk h.2⟩
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.closedIn_map_closeLft (h.1 a ha) hk
  | cons T n ts vs _ ihv =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact hlist vs ihv B k hk h
  | fnPtr n C τs τ ihs ih =>
      intro B k hk h
      have hk' : (n :: B)[k + 1]? = some βs.length := by simpa using hk
      simp only [Value.closeLft, Value.LCv, LftVarConstraint.closeLft, List.mem_map] at h ⊢
      refine ⟨?_, hlist τs ihs (n :: B) (k + 1) hk' h.2.1, ih (n :: B) (k + 1) hk' h.2.2⟩
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨LftVar.closedIn_map_closeLft (h.1 c hc).1 hk',
        LftVar.closedIn_map_closeLft (h.1 c hc).2 hk'⟩
  | ifThenElse s a b iha ihb =>
      intro B k hk h
      simp only [Value.closeLft, Value.LCv] at h ⊢
      exact ⟨iha B k hk h.1, ihb B k hk h.2⟩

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
  | @adt _ _ _ _ αs αs' τs τs' hτ hτ' hlenα hα hlen hends ih =>
      subst_vars
      refine ⟨fun α hαm => ?_, lcv_of_get hlen fun j hj => ih j hj (lcv_get hlc.2 hj)⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hαm
      rw [hα i (by omega)]
      exact LftVar.LC_endLifetime (hlc.1 _ (List.getElem_mem (by omega)))
  | cons hτ hτ' hlenτ hcompat hlenυ hendsυ ihυ =>
      subst_vars
      exact lcv_of_get hlenυ fun k hk => ihυ k hk (lcv_get hlc hk)
  | bot hτ hτ' => subst_vars; trivial
  | @fnPtr Γ₀ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he₀ he₁ hfr hΓ' hlen hlen' _ hcl _
      hcl₀ hC ihs ih =>
      subst he₀; subst he₁; subst hC
      simp only [Value.LCv] at hlc ⊢
      have hk : (n :: A)[0]? = some βs.length := by simp [hfr.1]
      refine ⟨?_, lcv_of_get hlen' fun k hk' => ?_, ?_⟩
      · intro c hc
        simp only [LftVarConstraint.closeBody, LftVarConstraint.closeLft, endConstraints,
          LftVarConstraint.openBody, LftVarConstraint.openLft, List.map_map, List.mem_map,
          Function.comp_apply] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        exact ⟨LftVar.closedIn_map_closeLft
            (LftVar.LC_endLifetime (LftVar.closedIn_bind_openLft (hlc.1 c₀ hc₀).1 0 _)) hk,
          LftVar.closedIn_map_closeLft
            (LftVar.LC_endLifetime (LftVar.closedIn_bind_openLft (hlc.1 c₀ hc₀).2 0 _)) hk⟩
      · rw [hcl k hk', Value.closeBody]
        exact Value.LCv_closeLft_any βs _ (n :: A) 0 hk
          (ihs k hk' (Value.LCv_openLft_any _ (n :: A) 0 _ (lcv_get hlc.2.1 hk')))
      · rw [hcl₀, Value.closeBody]
        exact Value.LCv_closeLft_any βs _ (n :: A) 0 hk
          (ih (Value.LCv_openLft_any _ (n :: A) 0 _ hlc.2.2))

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
