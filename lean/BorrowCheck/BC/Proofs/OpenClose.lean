/-
  BorrowCheck.BC.Proofs.OpenClose — opening a binder closed at the same
  lifetimes, and erasing the layout annotations.

  `End-FnPtr` closes the ended components of a function pointer back at the
  fresh lifetimes `β⃗` it opened them with. Re-opening them at `β⃗` gives them back
  when they have no dangling bound lifetime (`Value.openLft_closeLft`). The ended
  components may carry arbitrary layout annotations (`End-Bottom`), whose bound
  lifetimes are not controlled; the predicates that ignore the layout
  annotations (`no_lifetime_for`) only see the type with its layout annotations
  erased (`Value.eraseLayout`), whose closedness is controlled. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-! ### Opening at the lifetimes a value was closed at -/

/-- Opening at `β⃗` a lifetime closed at `β⃗` gives it back, when it is closed under
    the enclosing binders. -/
theorem LftVar.openLft_closeLft {A : List Nat} (βs : List Lifetime) {a : Option LftVar}
    (h : LftVar.ClosedIn A a) :
    (a.map (LftVar.closeLft A.length βs)).bind (LftVar.openLft A.length (βs.map some)) = a := by
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · simp only [Option.map_some, LftVar.closeLft]
    rcases hi : βs.idxOf? γ with _ | i
    · simp [LftVar.openLft]
    · obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hi
      simp [LftVar.openLft, List.getElem?_eq_getElem hlt, heq, LftVar.ofOpt]
  · simp only [LftVar.ClosedIn] at h
    have hd : d ≠ A.length := by
      obtain ⟨hlt, -⟩ := h
      omega
    simp [LftVar.closeLft, LftVar.openLft, hd]

/-- `LftVar.openLft_closeLft` for constraints. -/
theorem LftVarConstraint.openLft_closeLft {A : List Nat} (βs : List Lifetime)
    {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer) :
    LftVarConstraint.openLft A.length (βs.map some)
      (LftVarConstraint.closeLft A.length βs C) = C := by
  simp only [LftVarConstraint.openLft, LftVarConstraint.closeLft, List.map_map,
    Function.comp_def]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left fun c hc => ?_
  rw [LftVar.openLft_closeLft βs (h c hc).1, LftVar.openLft_closeLft βs (h c hc).2]
  rfl

/-- Opening at `β⃗` a value closed at `β⃗` gives it back, when it is closed under
    the enclosing binders. -/
theorem Value.openLft_closeLft (βs : List Lifetime) (τ : Value) :
    ∀ (A : List Nat), τ.ClosedIn A →
      (τ.closeLft A.length βs).openLft A.length (βs.map some) = τ := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ (A : List Nat), τ.ClosedIn A →
      (τ.closeLft A.length βs).openLft A.length (βs.map some) = τ) →
      ∀ (A : List Nat), Values.ClosedIn A τs →
        (τs.map (Value.closeLft A.length βs)).map (Value.openLft A.length (βs.map some)) =
          τs := by
    intro τs ih A h
    rw [Values.LC_iff] at h
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun τ hτ => ih τ hτ A (h τ hτ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro A _; simp only [Value.closeLft, Value.openLft]
  | tuple τs ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, hlist τs ih A h]
  | mutBorrow α p c ihp ihc =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, LftVar.openLft_closeLft βs h.1, ihp A h.2.1,
        ihc A h.2.2]
  | shrBorrow α τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, LftVar.openLft_closeLft βs h.1, ih A h.2]
  | mutLoan α τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, LftVar.openLft_closeLft βs h.1, ih A h.2]
  | shrLoan α τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, LftVar.openLft_closeLft βs h.1, ih A h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, LftVar.openLft_closeLft βs h.1, ihp A h.2.1,
        ihc A h.2.2.1, LftVar.openLft_closeLft βs h.2.2.2.1, ihf A h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, LftVar.openLft_closeLft βs h.1, ihp A h.2.1,
        LftVar.openLft_closeLft βs h.2.2.1, ihf A h.2.2.2]
  | box τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, ih A h]
  | bot τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, ih A h]
  | adt T αs τs ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, hlist τs ih A h.2, List.map_map,
        Function.comp_def]
      congr 1
      conv_rhs => rw [← List.map_id αs]
      exact List.map_congr_left fun α hα => LftVar.openLft_closeLft βs (h.1 α hα)
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, hlist τs ihτ A h.1, hlist υs ihυ A h.2]
  | fnPtr n C τs τ ihs ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      have hC := LftVarConstraint.openLft_closeLft (A := n :: A) βs h.1
      simp only [List.length_cons] at hC
      simp only [Value.closeLft, Value.openLft, hC]
      have := hlist τs ihs (n :: A) h.2.1
      have h' := ih (n :: A) h.2.2
      simp only [List.length_cons] at this h'
      rw [this, h']
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.openLft, ih₀ A h.1, ih₁ A h.2]

/-- `Value.openLft_closeLft` at the outermost binder. -/
theorem Value.openBody_closeBody (βs : List Lifetime) {τ : Value} (h : τ.Closed) :
    (τ.closeBody βs).openBody (βs.map some) = τ :=
  Value.openLft_closeLft βs τ [] h

/-- `LftVarConstraint.openLft_closeLft` at the outermost binder. -/
theorem LftVarConstraint.openBody_closeBody (βs : List Lifetime) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed C) :
    LftVarConstraint.openBody (βs.map some) (LftVarConstraint.closeBody βs C) = C :=
  LftVarConstraint.openLft_closeLft (A := []) βs h

/-! ### Closing a value -/

private theorem LftVar.closedIn_append {α : Option LftVar} {A : List Nat}
    (B : List Nat) (h : LftVar.ClosedIn A α) : LftVar.ClosedIn (A ++ B) α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · trivial
  · trivial
  · simp only [LftVar.ClosedIn] at h ⊢
    obtain ⟨hd, hi⟩ := h
    exact ⟨by simp only [List.length_append]; omega,
      by rw [List.getElem_append_left hd]; exact hi⟩

/-- Closing a lifetime at the binder `A.length` keeps it closed under the
    enclosing binders and the new binder. -/
theorem LftVar.closedIn_closeLft {A : List Nat} (βs : List Lifetime) {a : Option LftVar}
    (h : LftVar.ClosedIn A a) :
    LftVar.ClosedIn (A ++ [βs.length]) (a.map (LftVar.closeLft A.length βs)) := by
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · trivial
  · simp only [Option.map_some, LftVar.closeLft]
    rcases hi : βs.idxOf? γ with _ | i
    · trivial
    · obtain ⟨hlt, -, -⟩ := List.idxOf?_eq_some_iff.mp hi
      simp [LftVar.ClosedIn, hlt]
  · simp only [Option.map_some, LftVar.closeLft]
    exact LftVar.closedIn_append _ h

/-- `LftVar.closedIn_closeLft` for constraints. -/
theorem LftVarConstraint.closedIn_closeLft {A : List Nat} (βs : List Lifetime)
    {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer) :
    ∀ c ∈ LftVarConstraint.closeLft A.length βs C,
      LftVar.ClosedIn (A ++ [βs.length]) c.shorter ∧
        LftVar.ClosedIn (A ++ [βs.length]) c.longer := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact ⟨LftVar.closedIn_closeLft βs (h c₀ hc₀).1, LftVar.closedIn_closeLft βs (h c₀ hc₀).2⟩

/-- Closing a value at the binder `A.length` keeps it closed under the enclosing
    binders and the new binder. -/
theorem Value.closedIn_closeLft (βs : List Lifetime) (τ : Value) :
    ∀ (A : List Nat), τ.ClosedIn A → (τ.closeLft A.length βs).ClosedIn (A ++ [βs.length]) := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ (A : List Nat), τ.ClosedIn A →
      (τ.closeLft A.length βs).ClosedIn (A ++ [βs.length])) →
      ∀ (A : List Nat), Values.ClosedIn A τs →
        Values.ClosedIn (A ++ [βs.length]) (τs.map (Value.closeLft A.length βs)) := by
    intro τs ih A h
    rw [Values.LC_iff] at h ⊢
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ A (h τ₀ hτ₀)
  induction τ using Value.induct with
  | lit | var | symbolic => intro A _; simp only [Value.closeLft, Value.ClosedIn]
  | tuple τs ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact hlist τs ih A h
  | mutBorrow α p c ihp ihc =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨LftVar.closedIn_closeLft βs h.1, ihp A h.2.1, ihc A h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨LftVar.closedIn_closeLft βs h.1, ih A h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨LftVar.closedIn_closeLft βs h.1, ih A h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨LftVar.closedIn_closeLft βs h.1, ih A h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨LftVar.closedIn_closeLft βs h.1, ihp A h.2.1, ihc A h.2.2.1,
        LftVar.closedIn_closeLft βs h.2.2.2.1, ihf A h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨LftVar.closedIn_closeLft βs h.1, ihp A h.2.1,
        LftVar.closedIn_closeLft βs h.2.2.1, ihf A h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ih A h
  | bot τ ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ih A h
  | adt T αs τs ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      refine ⟨fun a ha => ?_, hlist τs ih A h.2⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact LftVar.closedIn_closeLft βs (h.1 a₀ ha₀)
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨hlist τs ihτ A h.1, hlist υs ihυ A h.2⟩
  | fnPtr n C τs τ ihs ih =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      have hC := LftVarConstraint.closedIn_closeLft (A := n :: A) βs h.1
      have hs := hlist τs ihs (n :: A) h.2.1
      have ht := ih (n :: A) h.2.2
      simp only [List.length_cons, List.cons_append] at hC hs ht
      exact ⟨hC, hs, ht⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [Value.ClosedIn] at h
      simp only [Value.closeLft, Value.ClosedIn]
      exact ⟨ih₀ A h.1, ih₁ A h.2⟩

/-! ### Erasing the layout annotations -/

/-- A closed value has a closed erasure. -/
theorem Value.closedIn_eraseLayout (τ : Value) :
    ∀ (A : List Nat), τ.ClosedIn A → τ.eraseLayout.ClosedIn A := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ (A : List Nat), τ.ClosedIn A →
      τ.eraseLayout.ClosedIn A) → ∀ (A : List Nat), Values.ClosedIn A τs →
        Values.ClosedIn A (τs.map Value.eraseLayout) := by
    intro τs ih A h
    rw [Values.LC_iff] at h ⊢
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ A (h τ₀ hτ₀)
  induction τ using Value.induct with
  | lit | var | symbolic => intro A _; simp only [Value.eraseLayout, Value.ClosedIn]
  | tuple τs ih =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢; exact hlist τs ih A h
  | mutBorrow α p c ihp ihc =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp A h.2.1, ihc A h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢; exact ⟨h.1, ih A h.2⟩
  | mutLoan α τ ih =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢; exact ⟨h.1, ih A h.2⟩
  | shrLoan α τ ih =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢; exact ⟨h.1, ih A h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp A h.2.1, ihc A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  | box τ ih => intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢; exact ih A h
  | bot τ _ => intro A _; simp only [Value.eraseLayout, Value.ClosedIn, Values.ClosedIn]
  | adt T αs τs ih =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢
      exact ⟨h.1, hlist τs ih A h.2⟩
  | cons T n τs υs _ ihυ =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn, Values.ClosedIn] at h ⊢
      exact ⟨trivial, hlist υs ihυ A h.2⟩
  | fnPtr n C τs τ ihs ih =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢
      exact ⟨h.1, hlist τs ihs (n :: A) h.2.1, ih (n :: A) h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h; simp only [Value.eraseLayout, Value.ClosedIn] at h ⊢
      exact ⟨ih₀ A h.1, ih₁ A h.2⟩

/-- A closed-at-`β⃗` lifetime does not mention `β⃗`. -/
theorem LftVar.not_mem_freeLifetimes_closeLft {k : Nat} {βs : List Lifetime} {β : Lifetime}
    (hβ : β ∈ βs) (a : Option LftVar) :
    β ∉ LftVar.freeLifetimes (a.map (LftVar.closeLft k βs)) := by
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.freeLifetimes, LftVar.toFree?]
  · simp only [Option.map_some, LftVar.closeLft]
    rcases hi : βs.idxOf? γ with _ | i
    · have hγ : γ ∉ βs := List.idxOf?_eq_none_iff.mp hi
      simp only [LftVar.freeLifetimes, LftVar.toFree?, Option.toList_some, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
      rintro rfl
      exact hγ hβ
    · simp [LftVar.freeLifetimes, LftVar.toFree?]
  · simp [LftVar.closeLft, LftVar.freeLifetimes, LftVar.toFree?]

/-- Closed-at-`β⃗` constraints do not mention `β⃗`. -/
theorem LftVarConstraint.not_mem_lifetimes_closeLft {k : Nat} {βs : List Lifetime}
    {β : Lifetime} (hβ : β ∈ βs) (C : List LftVarConstraint) :
    β ∉ LftVarConstraint.lifetimes (LftVarConstraint.closeLft k βs C) := by
  intro h
  obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp h
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  rcases hm with hm | hm
  · exact LftVar.not_mem_freeLifetimes_closeLft hβ c₀.shorter hm
  · exact LftVar.not_mem_freeLifetimes_closeLft hβ c₀.longer hm

/-- A closed-at-`β⃗` value does not mention `β⃗`. -/
theorem Value.not_mem_lifetimes_closeLft {βs : List Lifetime} {β : Lifetime}
    (hβ : β ∈ βs) (τ : Value) : ∀ k, β ∉ (τ.closeLft k βs).lifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k, β ∉ (τ.closeLft k βs).lifetimes) →
      ∀ k, β ∉ (τs.map (Value.closeLft k βs)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih k hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty β)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ k hxτ
  have hl := fun k a => LftVar.not_mem_freeLifetimes_closeLft (k := k) hβ a
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp [Value.closeLft, Value.lifetimes]
  | tuple τs ih => intro k; simp only [Value.closeLft, Value.lifetimes]; exact hlist τs ih k
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hl k α, ihp k⟩, ihc k⟩
  | shrBorrow α τ ih =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | mutLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | shrLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | resLoan α p c β' f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨⟨hl k α, ihp k⟩, ihc k⟩, hl k β'⟩, ihf k⟩
  | resBorrow α p β' f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨hl k α, ihp k⟩, hl k β'⟩, ihf k⟩
  | box τ ih => intro k; simp only [Value.closeLft, Value.lifetimes]; exact ih k
  | bot τ ih => intro k; simp only [Value.closeLft, Value.lifetimes]; exact Finset.notMem_empty β
  | adt T αs τs ih =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨fun hm => ?_, hlist τs ih k⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, -, rfl⟩, hm⟩ := hm
      exact hl k a (by simpa [LftVar.freeLifetimes] using hm)
  | cons T n τs υs ihτ ihυ =>
      intro k; simp only [Value.closeLft, Value.lifetimes]
      exact hlist υs ihυ k
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨LftVarConstraint.not_mem_lifetimes_closeLft hβ C, hlist τs ihs (k + 1)⟩, ih (k + 1)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨ih₀ k, ih₁ k⟩

/-- A closed-at-`β⃗` value does not mention `β⃗`. -/
theorem Value.not_mem_fullLifetimes_closeLft {βs : List Lifetime} {β : Lifetime}
    (hβ : β ∈ βs) (τ : Value) : ∀ k, β ∉ (τ.closeLft k βs).fullLifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k, β ∉ (τ.closeLft k βs).fullLifetimes) →
      ∀ k, β ∉ (τs.map (Value.closeLft k βs)).foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih k hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_fullLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty β)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ k hxτ
  have hl := fun k a => LftVar.not_mem_freeLifetimes_closeLft (k := k) hβ a
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp [Value.closeLft, Value.fullLifetimes]
  | tuple τs ih => intro k; simp only [Value.closeLft, Value.fullLifetimes]; exact hlist τs ih k
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hl k α, ihp k⟩, ihc k⟩
  | shrBorrow α τ ih =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | mutLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | shrLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | resLoan α p c β' f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨⟨hl k α, ihp k⟩, ihc k⟩, hl k β'⟩, ihf k⟩
  | resBorrow α p β' f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨hl k α, ihp k⟩, hl k β'⟩, ihf k⟩
  | box τ ih => intro k; simp only [Value.closeLft, Value.fullLifetimes]; exact ih k
  | bot τ ih => intro k; simp only [Value.closeLft, Value.fullLifetimes]; exact ih k
  | adt T αs τs ih =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      refine ⟨fun hm => ?_, hlist τs ih k⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, -, rfl⟩, hm⟩ := hm
      exact hl k a (by simpa [LftVar.freeLifetimes] using hm)
  | cons T n τs υs ihτ ihυ =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hlist τs ihτ k, hlist υs ihυ k⟩
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨LftVarConstraint.not_mem_lifetimes_closeLft hβ C, hlist τs ihs (k + 1)⟩, ih (k + 1)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨ih₀ k, ih₁ k⟩

/-- `∀ α? ∈ τ, P(α?)`, for a predicate holding of the empty lifetime and of the
    bound lifetimes, only constrains the free lifetimes of `τ`. -/
theorem Value.allLifetimes_iff_lifetimes {P : Option LftVar → Prop} (hnone : P none)
    (hbound : ∀ b, P (some (.bound b))) :
    ∀ τ : Value, τ.allLifetimes P ↔ ∀ α ∈ τ.lifetimes, P (some (.free α)) := by
  have hv : ∀ x : Option LftVar, P x ↔ ∀ α ∈ LftVar.freeLifetimes x, P (some (.free α)) := by
    intro x
    rcases x with _ | (a | b)
    · simp [LftVar.freeLifetimes, LftVar.toFree?, hnone]
    · simp [LftVar.freeLifetimes, LftVar.toFree?]
    · simp [LftVar.freeLifetimes, LftVar.toFree?, hbound]
  have hlist : ∀ τs : List Value,
      (∀ τ ∈ τs, (τ.allLifetimes P ↔ ∀ α ∈ τ.lifetimes, P (some (.free α)))) →
      ((∀ τ ∈ τs, τ.allLifetimes P) ↔
        ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, P (some (.free α))) := by
    intro τs ih
    simp only [Values.mem_foldl_lifetimes_iff, Finset.notMem_empty, false_or]
    constructor
    · rintro h α ⟨τ, hτ, hα⟩
      exact (ih τ hτ).mp (h τ hτ) α hα
    · intro h τ hτ
      exact (ih τ hτ).mpr fun α hα => h α ⟨τ, hτ, hα⟩
  intro τ
  induction τ using Value.induct with
  | lit => simp [Value.allLifetimes, Value.lifetimes]
  | var => simp [Value.allLifetimes, Value.lifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        hv α, ihp, ihc, and_assoc]
  | mutLoan α τ ih =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        hv α, ih]
  | shrBorrow α τ ih =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        hv α, ih]
  | shrLoan α τ ih =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        hv α, ih]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        hv α, hv β, ihp, ihf]
      tauto
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        hv α, hv β, ihp, ihc, ihf]
      tauto
  | box τ ih => simp only [Value.allLifetimes, Value.lifetimes, ih]
  | tuple τs ih =>
      simp only [Value.allLifetimes, Value.lifetimes]
      exact hlist τs ih
  | adt T αs τs ih =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        hlist τs ih]
      refine and_congr_left' ⟨fun h a ha => ?_, fun h x hx => ?_⟩
      · simp only [List.mem_toFinset, List.mem_flatMap] at ha
        obtain ⟨x, hx, hm⟩ := ha
        exact (hv x).mp (h x hx) a (by simpa [LftVar.freeLifetimes] using hm)
      · refine (hv x).mpr fun a ha => h a ?_
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨x, hx, by simpa [LftVar.freeLifetimes] using ha⟩
  | cons T n τs υs _ ihυ =>
      simp only [Value.allLifetimes, Value.lifetimes]
      exact hlist υs ihυ
  | bot => simp [Value.allLifetimes, Value.lifetimes]
  | fnPtr n C τs τ ihs ih =>
      have hC : (∀ c ∈ C, P c.shorter ∧ P c.longer) ↔
          ∀ a ∈ LftVarConstraint.lifetimes C, P (some (.free a)) := by
        constructor
        · intro h a ha
          obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp ha
          rcases hm with hm | hm
          · exact (hv _).mp (h c hc).1 a hm
          · exact (hv _).mp (h c hc).2 a hm
        · intro h c hc
          exact ⟨(hv _).mpr fun a ha =>
              h a (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl ha⟩),
            (hv _).mpr fun a ha =>
              h a (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr ha⟩)⟩
      simp only [Value.allLifetimes, Value.lifetimes]
      rw [hC, hlist τs ihs, ih]
      simp only [Finset.mem_union, or_imp, forall_and, and_assoc]
  | symbolic => simp [Value.allLifetimes, Value.lifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.allLifetimes, Value.lifetimes, Finset.mem_union, or_imp, forall_and,
        ih₀, ih₁]

/-- `Γ ⊢ valid(τ)` holds exactly when every free lifetime of `τ` is live. -/
theorem Value.allValidLifetimes_iff_lifetimes {Γ : LftCtx} {τ : Value} :
    τ.AllValidLifetimes Γ ↔ ∀ α ∈ τ.lifetimes, LftLive Γ α := by
  rw [Value.allValidLifetimes_iff,
    Value.allLifetimes_iff_lifetimes LftLiveOptV_none (fun _ => LftLiveOptV_bound) τ]
  simp only [LftLiveOptV_free]

/-- Opening keeps the free lifetimes of a lifetime. -/
theorem LftVar.mem_freeLifetimes_openLft_of_mem {k : Nat} {a : List (Option Lifetime)}
    {x : Option LftVar} {α : Lifetime} (h : α ∈ LftVar.freeLifetimes x) :
    α ∈ LftVar.freeLifetimes (x.bind (LftVar.openLft k a)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.freeLifetimes, LftVar.toFree?] at h
  · simpa [LftVar.openLft] using h
  · simp [LftVar.freeLifetimes, LftVar.toFree?] at h

/-- A free lifetime of an opened lifetime is a free lifetime of the lifetime or
    an opening lifetime. -/
theorem LftVar.mem_freeLifetimes_openLft {k : Nat} {βs : List Lifetime}
    {x : Option LftVar} {α : Lifetime}
    (h : α ∈ LftVar.freeLifetimes (x.bind (LftVar.openLft k (βs.map some)))) :
    α ∈ LftVar.freeLifetimes x ∨ α ∈ βs := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.freeLifetimes, LftVar.toFree?] at h
  · left; simpa [LftVar.openLft] using h
  · right
    by_cases hd : d = k
    · subst hd
      rcases hi : βs[i]? with _ | β
      · simp [LftVar.openLft, hi, LftVar.freeLifetimes, LftVar.toFree?] at h
      · simp only [Option.bind_some, LftVar.openLft, if_true, List.getElem?_map, hi,
          Option.map_some, LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?,
          Option.toList_some, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_singleton] at h
        subst h
        exact List.mem_of_getElem? hi
    · simp [LftVar.openLft, hd, LftVar.freeLifetimes, LftVar.toFree?] at h

/-- Opening keeps the lifetimes of a value, and only adds opening lifetimes. -/
theorem Value.mem_lifetimes_openLft (βs : List Lifetime) (τ : Value) :
    ∀ k (α : Lifetime), (α ∈ τ.lifetimes → α ∈ (τ.openLft k (βs.map some)).lifetimes) ∧
      (α ∈ (τ.openLft k (βs.map some)).lifetimes → α ∈ τ.lifetimes ∨ α ∈ βs) := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k (α : Lifetime),
      (α ∈ τ.lifetimes → α ∈ (τ.openLft k (βs.map some)).lifetimes) ∧
      (α ∈ (τ.openLft k (βs.map some)).lifetimes → α ∈ τ.lifetimes ∨ α ∈ βs)) →
      ∀ k (α : Lifetime),
        (α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
          α ∈ (τs.map (Value.openLft k (βs.map some))).foldl
            (fun acc τ => acc ∪ τ.lifetimes) ∅) ∧
        (α ∈ (τs.map (Value.openLft k (βs.map some))).foldl
            (fun acc τ => acc ∪ τ.lifetimes) ∅ →
          α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ∨ α ∈ βs) := by
    intro τs ih k α
    constructor
    · intro h
      obtain ⟨τ, hτ, hα⟩ := (Values.mem_foldl_lifetimes_iff.mp h).resolve_left
        (Finset.notMem_empty α)
      exact Values.mem_foldl_lifetimes_iff.mpr
        (Or.inr ⟨_, List.mem_map_of_mem hτ, (ih τ hτ k α).1 hα⟩)
    · intro h
      obtain ⟨τ', hτ', hα⟩ := (Values.mem_foldl_lifetimes_iff.mp h).resolve_left
        (Finset.notMem_empty α)
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact ((ih τ hτ k α).2 hα).imp_left fun h' =>
        Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, h'⟩)
  have hl : ∀ k (x : Option LftVar) (α : Lifetime),
      (α ∈ LftVar.freeLifetimes x →
        α ∈ LftVar.freeLifetimes (x.bind (LftVar.openLft k (βs.map some)))) ∧
      (α ∈ LftVar.freeLifetimes (x.bind (LftVar.openLft k (βs.map some))) →
        α ∈ LftVar.freeLifetimes x ∨ α ∈ βs) :=
    fun _ _ _ => ⟨LftVar.mem_freeLifetimes_openLft_of_mem, LftVar.mem_freeLifetimes_openLft⟩
  induction τ using Value.induct with
  | lit | var | symbolic => intro k α; simp [Value.openLft, Value.lifetimes]
  | bot τ _ => intro k α; simp [Value.openLft, Value.lifetimes]
  | tuple τs ih => intro k α; simpa only [Value.openLft, Value.lifetimes] using hlist τs ih k α
  | box τ ih => intro k α; simpa only [Value.openLft, Value.lifetimes] using ih k α
  | mutBorrow x p c ihp ihc =>
      intro k α
      simp only [Value.openLft, Value.lifetimes, Finset.mem_union]
      have h1 := hl k x α; have h2 := ihp k α; have h3 := ihc k α
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl (h1.1 h))
        · exact Or.inl (Or.inr (h2.1 h))
        · exact Or.inr (h3.1 h)
      · rintro ((h | h) | h)
        · exact (h1.2 h).imp_left fun h => Or.inl (Or.inl h)
        · exact (h2.2 h).imp_left fun h => Or.inl (Or.inr h)
        · exact (h3.2 h).imp_left fun h => Or.inr h
  | shrBorrow x τ ih | mutLoan x τ ih | shrLoan x τ ih =>
      intro k α
      simp only [Value.openLft, Value.lifetimes, Finset.mem_union]
      have h1 := hl k x α; have h2 := ih k α
      constructor
      · rintro (h | h)
        · exact Or.inl (h1.1 h)
        · exact Or.inr (h2.1 h)
      · rintro (h | h)
        · exact (h1.2 h).imp_left Or.inl
        · exact (h2.2 h).imp_left Or.inr
  | resBorrow x p y f ihp ihf =>
      intro k α
      simp only [Value.openLft, Value.lifetimes, Finset.mem_union]
      have h1 := hl k x α; have h2 := ihp k α; have h3 := hl k y α; have h4 := ihf k α
      constructor
      · rintro (((h | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl (h1.1 h)))
        · exact Or.inl (Or.inl (Or.inr (h2.1 h)))
        · exact Or.inl (Or.inr (h3.1 h))
        · exact Or.inr (h4.1 h)
      · rintro (((h | h) | h) | h)
        · exact (h1.2 h).imp_left fun h => Or.inl (Or.inl (Or.inl h))
        · exact (h2.2 h).imp_left fun h => Or.inl (Or.inl (Or.inr h))
        · exact (h3.2 h).imp_left fun h => Or.inl (Or.inr h)
        · exact (h4.2 h).imp_left fun h => Or.inr h
  | resLoan x p c y f ihp ihc ihf =>
      intro k α
      simp only [Value.openLft, Value.lifetimes, Finset.mem_union]
      have h1 := hl k x α; have h2 := ihp k α; have h3 := ihc k α; have h4 := hl k y α
      have h5 := ihf k α
      constructor
      · rintro ((((h | h) | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (h1.1 h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (h2.1 h))))
        · exact Or.inl (Or.inl (Or.inr (h3.1 h)))
        · exact Or.inl (Or.inr (h4.1 h))
        · exact Or.inr (h5.1 h)
      · rintro ((((h | h) | h) | h) | h)
        · exact (h1.2 h).imp_left fun h => Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact (h2.2 h).imp_left fun h => Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact (h3.2 h).imp_left fun h => Or.inl (Or.inl (Or.inr h))
        · exact (h4.2 h).imp_left fun h => Or.inl (Or.inr h)
        · exact (h5.2 h).imp_left fun h => Or.inr h
  | adt T αs τs ih =>
      intro k α
      simp only [Value.openLft, Value.lifetimes, Finset.mem_union]
      have h2 := hlist τs ih k α
      have hfa : ∀ (xs : List (Option LftVar)),
          α ∈ (xs.flatMap fun x => (LftVar.toFree? x).toList).toFinset ↔
            ∃ x ∈ xs, α ∈ LftVar.freeLifetimes x := by
        intro xs
        simp [LftVar.freeLifetimes]
      constructor
      · rintro (h | h)
        · obtain ⟨x, hx, hα⟩ := (hfa _).mp h
          exact Or.inl ((hfa _).mpr ⟨_, List.mem_map_of_mem hx, (hl k x α).1 hα⟩)
        · exact Or.inr (h2.1 h)
      · rintro (h | h)
        · obtain ⟨x', hx', hα⟩ := (hfa _).mp h
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
          exact ((hl k x α).2 hα).imp_left fun h => Or.inl ((hfa _).mpr ⟨x, hx, h⟩)
        · exact (h2.2 h).imp_left Or.inr
  | cons T n τs υs _ ihυ =>
      intro k α
      simpa only [Value.openLft, Value.lifetimes] using hlist υs ihυ k α
  | fnPtr n C τs τ ihs ih =>
      intro k α
      simp only [Value.openLft, Value.lifetimes, Finset.mem_union]
      have h2 := hlist τs ihs (k + 1) α; have h3 := ih (k + 1) α
      have hC : (α ∈ LftVarConstraint.lifetimes C →
          α ∈ LftVarConstraint.lifetimes (LftVarConstraint.openLft (k + 1) (βs.map some) C)) ∧
          (α ∈ LftVarConstraint.lifetimes (LftVarConstraint.openLft (k + 1) (βs.map some) C) →
            α ∈ LftVarConstraint.lifetimes C ∨ α ∈ βs) := by
        constructor
        · intro h
          obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp h
          refine LftVarConstraint.mem_lifetimes_iff.mpr ⟨_, List.mem_map_of_mem hc, ?_⟩
          rcases hm with hm | hm
          · exact Or.inl ((hl (k + 1) c.shorter α).1 hm)
          · exact Or.inr ((hl (k + 1) c.longer α).1 hm)
        · intro h
          obtain ⟨c', hc', hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp h
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          rcases hm with hm | hm
          · exact ((hl (k + 1) c.shorter α).2 hm).imp_left fun h =>
              LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl h⟩
          · exact ((hl (k + 1) c.longer α).2 hm).imp_left fun h =>
              LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr h⟩
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl (hC.1 h))
        · exact Or.inl (Or.inr (h2.1 h))
        · exact Or.inr (h3.1 h)
      · rintro ((h | h) | h)
        · exact (hC.2 h).imp_left fun h => Or.inl (Or.inl h)
        · exact (h2.2 h).imp_left fun h => Or.inl (Or.inr h)
        · exact (h3.2 h).imp_left fun h => Or.inr h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k α
      simp only [Value.openLft, Value.lifetimes, Finset.mem_union]
      have h1 := ih₀ k α; have h2 := ih₁ k α
      constructor
      · rintro (h | h)
        · exact Or.inl (h1.1 h)
        · exact Or.inr (h2.1 h)
      · rintro (h | h)
        · exact (h1.2 h).imp_left Or.inl
        · exact (h2.2 h).imp_left Or.inr

/-- Erasing the layout annotations commutes with shifting. -/
theorem Value.eraseLayout_shiftLft (τ : Value) :
    ∀ c, (τ.shiftLft c).eraseLayout = τ.eraseLayout.shiftLft c := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ c,
      (τ.shiftLft c).eraseLayout = τ.eraseLayout.shiftLft c) →
      ∀ c, (τs.map (Value.shiftLft c)).map Value.eraseLayout =
        (τs.map Value.eraseLayout).map (Value.shiftLft c) := by
    intro τs ih c
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ c
  induction τ using Value.induct with
  | lit | var | symbolic => intro c; simp only [Value.shiftLft, Value.eraseLayout]
  | tuple τs ih => intro c; simp only [Value.shiftLft, Value.eraseLayout, hlist τs ih c]
  | mutBorrow α p q ihp ihq =>
      intro c; simp only [Value.shiftLft, Value.eraseLayout, ihp c, ihq c]
  | shrBorrow α τ ih => intro c; simp only [Value.shiftLft, Value.eraseLayout, ih c]
  | mutLoan α τ ih => intro c; simp only [Value.shiftLft, Value.eraseLayout, ih c]
  | shrLoan α τ ih => intro c; simp only [Value.shiftLft, Value.eraseLayout, ih c]
  | resLoan α p q β f ihp ihq ihf =>
      intro c; simp only [Value.shiftLft, Value.eraseLayout, ihp c, ihq c, ihf c]
  | resBorrow α p β f ihp ihf =>
      intro c; simp only [Value.shiftLft, Value.eraseLayout, ihp c, ihf c]
  | box τ ih => intro c; simp only [Value.shiftLft, Value.eraseLayout, ih c]
  | bot τ _ => intro c; simp only [Value.shiftLft, Value.eraseLayout, List.map_nil]
  | adt T αs τs ih => intro c; simp only [Value.shiftLft, Value.eraseLayout, hlist τs ih c]
  | cons T n τs υs _ ihυ =>
      intro c; simp only [Value.shiftLft, Value.eraseLayout, hlist υs ihυ c, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      intro c; simp only [Value.shiftLft, Value.eraseLayout, hlist τs ihs (c + 1), ih (c + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c; simp only [Value.shiftLft, Value.eraseLayout, ih₀ c, ih₁ c]

/-- `Γ ⊢ valid(τ)` is monotone in the live lifetimes. -/
theorem Value.AllValidLifetimes.mono {Γ Γ' : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) {τ : Value} (h : τ.AllValidLifetimes Γ) :
    τ.AllValidLifetimes Γ' := by
  rw [Value.allValidLifetimes_iff_lifetimes] at h ⊢
  exact fun α hα => hmap α (h α hα)

/-- Shifting a value with valid lifetimes keeps them valid. -/
theorem Value.AllValidLifetimes.shiftLft {Γ : LftCtx} {τ : Value} (h : τ.AllValidLifetimes Γ)
    (c : Nat) : (τ.shiftLft c).AllValidLifetimes Γ := by
  rw [Value.allValidLifetimes_iff_lifetimes, Value.lifetimes_shiftLft]
  exact Value.allValidLifetimes_iff_lifetimes.mp h

/-- `Value.AllValidLifetimes` implies liveness of every lifetime the value mentions. -/
theorem Value.lifetimes_allLive {Γ : LftCtx} {τ : Value} (h : Value.AllValidLifetimes Γ τ) :
    ∀ α ∈ τ.lifetimes, LftLive Γ α :=
  Value.allValidLifetimes_iff_lifetimes.mp h

/-- A value whose free lifetimes are all live has valid lifetimes. -/
theorem Value.allLive_of_lifetimes {Γ : LftCtx} (τ : Value)
    (h : ∀ α ∈ τ.lifetimes, LftLive Γ α) : Value.AllValidLifetimes Γ τ :=
  Value.allValidLifetimes_iff_lifetimes.mpr h

/-- `no_lifetime_for(Γ, τ)` makes every free lifetime of `τ` live. -/
theorem Value.noLifetimeFor.lifetimes_live {Γ : LftCtx} {τ : Value} (h : τ.noLifetimeFor Γ) :
    ∀ α ∈ τ.lifetimes, LftLive Γ α := by
  have hfreeL : ∀ {Γ : LftCtx} {x : Option Lifetime}, LftLiveOpt Γ x →
      ∀ α ∈ LftVar.freeLifetimes (LftVar.ofOpt x), LftLive Γ α := by
    rintro Γ (_ | γ) hx α hα
    · simp at hα
    · simp only [LftVar.freeLifetimes_ofOpt, Option.toList_some, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hα
      subst hα
      exact LftLiveOpt_some.mp hx
  have hlist : ∀ {Γ : LftCtx} (τs : List Value),
      (∀ τ ∈ τs, ∀ α ∈ τ.lifetimes, LftLive Γ α) →
      ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, LftLive Γ α := by
    intro Γ τs ih α hα
    obtain ⟨τ, hτ, hα⟩ := (Values.mem_foldl_lifetimes_iff.mp hα).resolve_left
      (Finset.notMem_empty α)
    exact ih τ hτ α hα
  induction h with
  | lit he => subst he; simp [Value.lifetimes]
  | var he => subst he; simp [Value.lifetimes]
  | bot he => subst he; simp [Value.lifetimes]
  | symbolic he => subst he; simp [Value.lifetimes]
  | tuple he _ ih =>
      subst he
      simp only [Value.lifetimes]
      exact hlist _ fun τ hτ => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        exact ih i hi
  | box he _ ih =>
      subst he
      simpa only [Value.lifetimes] using ih
  | mutBorrow he hα _ _ ihp ihc =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha
      rcases ha with (ha | ha) | ha
      · exact hfreeL hα a ha
      · exact ihp a ha
      · exact ihc a ha
  | shrBorrow he hα _ ih =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha
      rcases ha with ha | ha
      · exact hfreeL hα a ha
      · exact ih a ha
  | mutLoan he hα _ ih =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha
      rcases ha with ha | ha
      · exact hfreeL hα a ha
      · exact ih a ha
  | shrLoan he hα _ ih =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha
      rcases ha with ha | ha
      · exact hfreeL hα a ha
      · exact ih a ha
  | resBorrow he hα hβ _ _ ihp ihf =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · exact hfreeL hα a ha
      · exact ihp a ha
      · exact hfreeL hβ a ha
      · exact ihf a ha
  | resLoan he hα hβ _ _ _ ihp ihc ihf =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha
      rcases ha with (((ha | ha) | ha) | ha) | ha
      · exact hfreeL hα a ha
      · exact ihp a ha
      · exact ihc a ha
      · exact hfreeL hβ a ha
      · exact ihf a ha
  | @adt _ _ T αs τs he hαs _ ih =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at ha
        obtain ⟨_, ⟨x, hx, rfl⟩, hm⟩ := ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact hfreeL (hαs i hi) a (by simpa [LftVar.freeLifetimes] using hm)
      · exact hlist τs (fun τ hτ => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
          exact ih j hj) a ha
  | cons he _ ih =>
      subst he
      simp only [Value.lifetimes]
      exact hlist _ fun τ hτ => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact ih k hk
  | ifThenElse he _ _ ih₀ ih₁ =>
      subst he
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ih₀ a ha
      · exact ih₁ a ha
  | @fnPtr Γ v n C τs τ βs he hfr hC _ _ ihs ih =>
      subst he
      intro α hα
      have hαβ : α ∉ βs := fun hαβ => hfr.not_mem hαβ (Finset.mem_union_right _ hα)
      have hback : LftLive (Γ.addLives βs) α → LftLive Γ α := fun h' =>
        (LftLive.addLives_iff.mp h').resolve_right hαβ
      simp only [Value.lifetimes, Finset.mem_union] at hα
      rcases hα with (hα | hα) | hα
      · obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
        obtain ⟨a, b, hab, ha, hb⟩ := hC _ (List.mem_map_of_mem (f := fun c : LftVarConstraint =>
          (⟨c.shorter.bind (LftVar.openLft 0 (βs.map some)),
            c.longer.bind (LftVar.openLft 0 (βs.map some))⟩ : LftVarConstraint)) hc)
        injection hab with ha' hb'
        rw [LftVar.monadLift_eq_ofOpt] at ha' hb'
        rcases hm with hm | hm
        · have hm' := LftVar.mem_freeLifetimes_openLft_of_mem (k := 0) (a := βs.map some) hm
          rw [ha'] at hm'
          exact hback (hfreeL ha α hm')
        · have hm' := LftVar.mem_freeLifetimes_openLft_of_mem (k := 0) (a := βs.map some) hm
          rw [hb'] at hm'
          exact hback (hfreeL hb α hm')
      · obtain ⟨τ', hτ', hα⟩ := (Values.mem_foldl_lifetimes_iff.mp hα).resolve_left
          (Finset.notMem_empty α)
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ'
        exact hback (ihs k hk α ((Value.mem_lifetimes_openLft βs τs[k] 0 α).1 hα))
      · exact hback (ih α ((Value.mem_lifetimes_openLft βs τ 0 α).1 hα))

/-- `no_lifetime_for(Γ, τ)` implies `Γ ⊢ valid(τ)`. -/
theorem Value.noLifetimeFor.allValid {Γ : LftCtx} {τ : Value} (h : τ.noLifetimeFor Γ) :
    τ.AllValidLifetimes Γ :=
  Value.allValidLifetimes_iff_lifetimes.mpr h.lifetimes_live

/-! ### Lifetime maps outside the layout annotations -/

/-- Mapping the free lifetimes outside the layout annotations, then erasing every
    free lifetime, is erasing every free lifetime. -/
theorem Value.mapOptLifetimes_const_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimesNoLayout g).mapOptLifetimes (fun _ => none) =
      τ.mapOptLifetimes (fun _ => none) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_mapFree, Function.comp_def,
        ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_mapFree, Function.comp_def, ih]
  | box τ ih => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih]
  | bot τ ih => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_mapFree, Function.comp_def,
        ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_mapFree, Function.comp_def,
        ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map,
        Function.comp_def, LftVar.mapFree_mapFree, Function.comp_def]
      rw [List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map,
        Function.comp_def]
      rw [List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map,
        Function.comp_def, ih, LftVarConstraint.mapFree_comp]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- `Value.WellFormedL.mapOptLifetimes_iff` for the map outside the layout
    annotations: both have the same erasure of their free lifetimes. -/
theorem Value.WellFormedL.mapOptLifetimesNoLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (g : Option Lifetime → Option Lifetime) (τ : Value)
    (hc : τ.Closed := by lcv_close) :
    (τ.mapOptLifetimesNoLayout g).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  have hc' : (τ.mapOptLifetimesNoLayout g).Closed := Value.closed_of_eraseFree_eq
    (Value.mapOptLifetimes_const_mapOptLifetimesNoLayout g τ) hc
  rw [← Value.WellFormedL.mapOptLifetimes_iff hD (τ.mapOptLifetimesNoLayout g) (fun _ => none) hc',
    Value.mapOptLifetimes_const_mapOptLifetimesNoLayout,
    Value.WellFormedL.mapOptLifetimes_iff hD _ _ hc]

/-- A layout-preserving lifetime map does not change the shape. -/
theorem Value.shape_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) (τ : Value) :
    (τ.mapOptLifetimesNoLayout g).shape = τ.shape := by
  rw [← Value.shape_mapOptLifetimes (fun _ => none) (τ.mapOptLifetimesNoLayout g),
    Value.mapOptLifetimes_const_mapOptLifetimesNoLayout, Value.shape_mapOptLifetimes]


/-! ### Opened constraints as constraints between optional free lifetimes -/

/-- A closed constraint is the coercion of its free view. -/
theorem LftVarConstraint.toVar_toFree_of_closed {c : LftVarConstraint}
    (h : LftVar.ClosedIn [] c.shorter ∧ LftVar.ClosedIn [] c.longer) :
    (LftVarConstraint.toFree c).toVar = c := by
  obtain ⟨s, l⟩ := c
  have hs : LftVar.Closed s := h.1
  have hl : LftVar.Closed l := h.2
  simp only [LftVarConstraint.toFree, LftOptConstraint.toVar, hs.ofOpt_toFree?,
    hl.ofOpt_toFree?]

/-- On closed opened constraints, `openFree` is `openBody` up to the coercion. -/
theorem LftVarConstraint.map_toVar_openFree {βs : List (Option Lifetime)}
    {C : List LftVarConstraint} (h : LftVarConstraint.Closed (LftVarConstraint.openBody βs C)) :
    (LftVarConstraint.openFree βs C).map LftOptConstraint.toVar =
      LftVarConstraint.openBody βs C := by
  rw [LftVarConstraint.openFree, List.map_map]
  conv_rhs => rw [← List.map_id (LftVarConstraint.openBody βs C)]
  exact List.map_congr_left fun c hc => LftVarConstraint.toVar_toFree_of_closed (h c hc)

/-- Closing the free view of opened constraints at fresh lifetimes gives the
    constraints back. -/
theorem LftOptConstraint.closeBody_openFree {βs : List Lifetime} (hnd : βs.Nodup)
    {C : List LftVarConstraint} (h : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C)) :
    LftOptConstraint.closeBody βs (LftVarConstraint.openFree (βs.map some) C) = C := by
  rw [LftOptConstraint.closeBody, LftVarConstraint.map_toVar_openFree hcl,
    LftVarConstraint.closeBody_openBody hnd h]

/-- Coerced constraints between optional free lifetimes are closed. -/
theorem LftVarConstraint.closed_map_toVar (E : List LftOptConstraint) :
    LftVarConstraint.Closed (E.map LftOptConstraint.toVar) := by
  intro c hc
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
  exact ⟨LftVar.closedIn_ofOpt [] e.shorter, LftVar.closedIn_ofOpt [] e.longer⟩

/-- Valid constraints are closed. -/
theorem LftVarConstraint.AllValid.closed {Γ : LftCtx} {C : List LftVarConstraint}
    (h : LftVarConstraint.AllValid Γ C) : LftVarConstraint.Closed C := by
  intro c hc
  obtain ⟨a, b, rfl, -, -⟩ := h c hc
  simp only [LftVar.monadLift_eq_ofOpt]
  exact ⟨LftVar.closedIn_ofOpt [] a, LftVar.closedIn_ofOpt [] b⟩

/-- Live constraints are closed. -/
theorem LftVarConstraint.AllLive.closed {Γ : LftCtx} {C : List LftVarConstraint}
    (h : LftVarConstraint.AllLive Γ C) : LftVarConstraint.Closed C := by
  intro c hc
  obtain ⟨a, b, rfl, -, -⟩ := h c hc
  simp only [LftVar.monadLift_eq_ofOpt]
  exact ⟨LftVar.closedIn_ofOpt [] a, LftVar.closedIn_ofOpt [] b⟩

/-- The free view of valid opened constraints is valid. -/
theorem LftVarConstraint.AllValid.openFree {Γ : LftCtx} {βs : List (Option Lifetime)}
    {C : List LftVarConstraint} (h : LftVarConstraint.AllValid Γ (LftVarConstraint.openBody βs C)) :
    ∀ c ∈ LftVarConstraint.openFree βs C, LftLiveOpt Γ c.shorter ∧ LftLiveOpt Γ c.longer := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨a, b, rfl, ha, hb⟩ := h c₀ hc₀
  simp only [LftVarConstraint.toFree, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
  exact ⟨ha, hb⟩

/-- Coerced valid constraints are valid. -/
theorem LftVarConstraint.allValid_map_toVar {Γ : LftCtx} {E : List LftOptConstraint}
    (h : ∀ e ∈ E, LftLiveOpt Γ e.shorter ∧ LftLiveOpt Γ e.longer) :
    LftVarConstraint.AllValid Γ (E.map LftOptConstraint.toVar) := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  refine ⟨e.shorter, e.longer, ?_, (h e he).1, (h e he).2⟩
  simp only [LftOptConstraint.toVar, LftVar.monadLift_eq_ofOpt]

/-- Ended constraints are valid. -/
theorem endConstraints_valid (Γ : LftCtx) (C : List LftOptConstraint) :
    ∀ e ∈ endConstraints Γ C, LftLiveOpt Γ e.shorter ∧ LftLiveOpt Γ e.longer := by
  intro e he
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
  exact ⟨LftCtx.endLft_valid Γ c.shorter, LftCtx.endLft_valid Γ c.longer⟩

/-- `end_Γ(C) = C` when the endpoints of `C` are valid. -/
theorem endConstraints_eq_self {Γ : LftCtx} {C : List LftOptConstraint}
    (hlive : ∀ c ∈ C, LftLiveOpt Γ c.shorter ∧ LftLiveOpt Γ c.longer) :
    endConstraints Γ C = C := by
  rw [endConstraints]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left (fun c hc => ?_)
  rw [LftCtx.endLft_eq_self (hlive c hc).1, LftCtx.endLft_eq_self (hlive c hc).2]
  rfl

end BorrowCheck.BC

end
