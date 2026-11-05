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
      intro hd
      rw [hd, List.getElem?_eq_none le_rfl] at h
      exact h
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
    cases hd : A[d]? with
    | none => rw [hd] at h; exact h.elim
    | some m =>
        rw [hd] at h
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1, hd]
        exact h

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

/-- `τ` with the layout annotations erased: the type carried by a bottom and the
    type arguments of a constructor application. Proof-only. -/
def Value.eraseLayout : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map Value.eraseLayout)
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p.eraseLayout τ_c.eraseLayout
  | .shrBorrow α τ => .shrBorrow α τ.eraseLayout
  | .mutLoan α τ => .mutLoan α τ.eraseLayout
  | .shrLoan α τ => .shrLoan α τ.eraseLayout
  | .resBorrow α τ_p β τ_f => .resBorrow α τ_p.eraseLayout β τ_f.eraseLayout
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α τ_p.eraseLayout τ_c.eraseLayout β τ_f.eraseLayout
  | .box τ => .box τ.eraseLayout
  | .adt T αs τs => .adt T αs (τs.map Value.eraseLayout)
  | .cons T n _ υs => .cons T n [] (υs.map Value.eraseLayout)
  | .bot _ => .bot (.tuple [])
  | .fnPtr n C τs τ => .fnPtr n C (τs.map Value.eraseLayout) τ.eraseLayout
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.eraseLayout τ₁.eraseLayout

/-- Erasing the layout annotations commutes with opening. -/
theorem Value.eraseLayout_openLft (a : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k a).eraseLayout = τ.eraseLayout.openLft k a := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.openLft k a).eraseLayout = τ.eraseLayout.openLft k a) →
      ∀ k, (τs.map (Value.openLft k a)).map Value.eraseLayout =
        (τs.map Value.eraseLayout).map (Value.openLft k a) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft, Value.eraseLayout]
  | tuple τs ih => intro k; simp only [Value.openLft, Value.eraseLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | bot τ _ => intro k; simp only [Value.openLft, Value.eraseLayout, List.map_nil]
  | adt T αs τs ih => intro k; simp only [Value.openLft, Value.eraseLayout, hlist τs ih k]
  | cons T n τs υs _ ihυ =>
      intro k; simp only [Value.openLft, Value.eraseLayout, hlist υs ihυ k, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Value.openLft, Value.eraseLayout, hlist τs ihs (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ih₀ k, ih₁ k]

/-- Erasing the layout annotations commutes with closing. -/
theorem Value.eraseLayout_closeLft (βs : List Lifetime) (τ : Value) :
    ∀ k, (τ.closeLft k βs).eraseLayout = τ.eraseLayout.closeLft k βs := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.closeLft k βs).eraseLayout = τ.eraseLayout.closeLft k βs) →
      ∀ k, (τs.map (Value.closeLft k βs)).map Value.eraseLayout =
        (τs.map Value.eraseLayout).map (Value.closeLft k βs) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.closeLft, Value.eraseLayout]
  | tuple τs ih => intro k; simp only [Value.closeLft, Value.eraseLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | bot τ _ => intro k; simp only [Value.closeLft, Value.eraseLayout, List.map_nil]
  | adt T αs τs ih => intro k; simp only [Value.closeLft, Value.eraseLayout, hlist τs ih k]
  | cons T n τs υs _ ihυ =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, hlist υs ihυ k, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, hlist τs ihs (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ih₀ k, ih₁ k]

/-- The lifetimes of the erased value are lifetimes of the value. -/
theorem Value.allLifetimes_eraseLayout (τ : Value) :
    ∀ x ∈ τ.eraseLayout.allLifetimes, x ∈ τ.allLifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ x ∈ τ.eraseLayout.allLifetimes,
      x ∈ τ.allLifetimes) → ∀ x ∈ (τs.map Value.eraseLayout).foldl
        (fun acc τ => acc ∪ τ.allLifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Values.mem_foldl_allLifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro x hx; simp [Value.eraseLayout, Value.allLifetimes] at hx
  | tuple τs ih =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes] at hx ⊢
      exact ih x hx
  | bot τ _ => intro x hx; simp [Value.eraseLayout, Value.allLifetimes] at hx
  | adt T αs τs ih =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n τs υs _ ihυ =>
      intro x hx
      simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union,
        List.foldl_nil, Finset.notMem_empty, false_or] at hx ⊢
      exact Or.inr (hlist υs ihυ x hx)
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx; simp only [Value.eraseLayout, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp (ih₀ x) (ih₁ x)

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
theorem Value.not_mem_allLifetimes_closeLft {βs : List Lifetime} {β : Lifetime}
    (hβ : β ∈ βs) (τ : Value) : ∀ k, β ∉ (τ.closeLft k βs).allLifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k, β ∉ (τ.closeLft k βs).allLifetimes) →
      ∀ k, β ∉ (τs.map (Value.closeLft k βs)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih k hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty β)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ k hxτ
  have hl := fun k a => LftVar.not_mem_freeLifetimes_closeLft (k := k) hβ a
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp [Value.closeLft, Value.allLifetimes]
  | tuple τs ih => intro k; simp only [Value.closeLft, Value.allLifetimes]; exact hlist τs ih k
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hl k α, ihp k⟩, ihc k⟩
  | shrBorrow α τ ih =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | mutLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | shrLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hl k α, ih k⟩
  | resLoan α p c β' f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨⟨hl k α, ihp k⟩, ihc k⟩, hl k β'⟩, ihf k⟩
  | resBorrow α p β' f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨hl k α, ihp k⟩, hl k β'⟩, ihf k⟩
  | box τ ih => intro k; simp only [Value.closeLft, Value.allLifetimes]; exact ih k
  | bot τ ih => intro k; simp only [Value.closeLft, Value.allLifetimes]; exact ih k
  | adt T αs τs ih =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      refine ⟨fun hm => ?_, hlist τs ih k⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, -, rfl⟩, hm⟩ := hm
      exact hl k a (by simpa [LftVar.freeLifetimes] using hm)
  | cons T n τs υs ihτ ihυ =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hlist τs ihτ k, hlist υs ihυ k⟩
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨LftVarConstraint.not_mem_lifetimes_closeLft hβ C, hlist τs ihs (k + 1)⟩, ih (k + 1)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨ih₀ k, ih₁ k⟩

/-- `no_lifetime_for` ignores the layout annotations. -/
theorem Value.noLifetimeFor_eraseLayout_iff :
    ∀ (τ : Value) {Γ : LftCtx}, τ.eraseLayout.noLifetimeFor Γ ↔ τ.noLifetimeFor Γ := by
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.eraseLayout]
  case var => intros; simp only [Value.eraseLayout]
  case symbolic => intros; simp only [Value.eraseLayout]
  case bot => intros; simp only [Value.eraseLayout, Value.noLifetimeFor_bot]
  case tuple =>
    intro τs ih Γ
    simp only [Value.eraseLayout, Value.noLifetimeFor_tuple, List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [Value.eraseLayout, Value.noLifetimeFor_mutBorrow, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.noLifetimeFor_shrBorrow, ih]
  case mutLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.noLifetimeFor_mutLoan, ih]
  case shrLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.noLifetimeFor_shrLoan, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [Value.eraseLayout, Value.noLifetimeFor_resLoan, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [Value.eraseLayout, Value.noLifetimeFor_resBorrow, ihp, ihf]
  case box => intro τ ih Γ; simp only [Value.eraseLayout, Value.noLifetimeFor_box, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ; simp only [Value.eraseLayout, Value.noLifetimeFor_ifThenElse, ih₀, ih₁]
  case adt =>
    intro T αs τs ih Γ
    simp only [Value.eraseLayout, Value.noLifetimeFor_adt, List.forall_mem_map]
    exact and_congr_right' (forall₂_congr fun τ hτ => ih τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [Value.eraseLayout, Value.noLifetimeFor_cons, List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) n
    have hfr' : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).eraseLayout.allLifetimes) := by
      refine hfr.mono fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Value.allLifetimes_eraseLayout _ x hx)
    constructor
    · intro h
      obtain ⟨hC, hτs, hτ⟩ := Value.noLifetimeFor.fnPtr_forall (by simpa only [Value.eraseLayout]
        using h) (by simpa only [Value.eraseLayout] using hfr')
      rw [Value.noLifetimeFor_fnPtr]
      refine ⟨βs, hfr, hC, fun τ' hτ' => ?_, ?_⟩
      · exact ((ihop 0 (βs.map some)).1 τ' hτ').mp
          (by rw [Value.eraseLayout_openLft]; exact hτs _ (List.mem_map_of_mem hτ'))
      · exact ((ihop 0 (βs.map some)).2).mp (by rw [Value.eraseLayout_openLft]; exact hτ)
    · intro h
      obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall hfr
      simp only [Value.eraseLayout]
      rw [Value.noLifetimeFor_fnPtr]
      refine ⟨βs, by simpa only [Value.eraseLayout] using hfr', hC, fun τ' hτ' => ?_, ?_⟩
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
        rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).1 τ₀ hτ₀).mpr (hτs τ₀ hτ₀)
      · rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).2).mpr hτ

/-- A value with valid lifetimes has no dangling bound lifetime outside its
    layout annotations. -/
theorem Value.AllValidLifetimes.closed_eraseLayout :
    ∀ (τ : Value) {Γ : LftCtx}, τ.AllValidLifetimes Γ → τ.eraseLayout.ClosedIn [] := by
  have hα : ∀ {Γ : LftCtx} {α : Option LftVar}, LftLiveOptV Γ α → LftVar.ClosedIn [] α :=
    fun h => h.closed
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.eraseLayout, Value.ClosedIn]
  case var => intros; simp only [Value.eraseLayout, Value.ClosedIn]
  case symbolic => intros; simp only [Value.eraseLayout, Value.ClosedIn]
  case bot => intros; simp only [Value.eraseLayout, Value.ClosedIn, Values.ClosedIn]
  case tuple =>
    intro τs ih Γ h
    rw [Value.AllValidLifetimes_tuple] at h
    simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
    exact fun τ hτ => ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    rw [Value.AllValidLifetimes_mutBorrow] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ⟨hα h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    rw [Value.AllValidLifetimes_shrBorrow] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ⟨hα h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    rw [Value.AllValidLifetimes_mutLoan] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ⟨hα h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    rw [Value.AllValidLifetimes_shrLoan] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ⟨hα h.1, ih h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    rw [Value.AllValidLifetimes_resLoan] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ⟨hα h.1, ihp h.2.2.1, ihc h.2.2.2.1, hα h.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    rw [Value.AllValidLifetimes_resBorrow] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ⟨hα h.1, ihp h.2.2.1, hα h.2.1, ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    rw [Value.AllValidLifetimes_box] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ih h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    rw [Value.AllValidLifetimes_ifThenElse] at h
    simp only [Value.eraseLayout, Value.ClosedIn]
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case adt =>
    intro T αs τs ih Γ h
    rw [Value.AllValidLifetimes_adt] at h
    simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
    exact ⟨fun α hα' => hα (h.1 α hα'), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    rw [Value.AllValidLifetimes_cons] at h
    simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
    exact fun υ hυ => ihυ υ hυ (h υ hυ)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    rw [Value.AllValidLifetimes_fnPtr] at h
    obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
    have hβ : (βs.map some).length = n := by simp [hfr.1]
    have hopen : ∀ v : Value, (v.openBody (βs.map some)).eraseLayout.ClosedIn [] →
        v.eraseLayout.ClosedIn [n] := by
      intro v hv
      rw [Value.openBody, Value.eraseLayout_openLft] at hv
      exact Value.closedIn_of_openLft hβ _ [] hv
    simp only [Value.eraseLayout, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
    refine ⟨fun c hc => ?_, fun τ' hτ' => hopen τ' ((ihop 0 (βs.map some)).1 τ' hτ'
      (hτs _ hτ')), hopen τ ((ihop 0 (βs.map some)).2 hτ)⟩
    obtain ⟨a, b, hab, -, -⟩ := hC _ (List.mem_map_of_mem (f := fun c : LftVarConstraint =>
      (⟨c.shorter.bind (LftVar.openLft 0 (βs.map some)),
        c.longer.bind (LftVar.openLft 0 (βs.map some))⟩ : LftVarConstraint)) hc)
    injection hab with ha hb
    have ha' : LftVar.ClosedIn [] (c.shorter.bind (LftVar.openLft ([] : List Nat).length
        (βs.map some))) := by
      rw [List.length_nil, ha]; exact LftVar.closedIn_bind_free [] a
    have hb' : LftVar.ClosedIn [] (c.longer.bind (LftVar.openLft ([] : List Nat).length
        (βs.map some))) := by
      rw [List.length_nil, hb]; exact LftVar.closedIn_bind_free [] b
    exact ⟨LftVar.closedIn_of_openLft (A := []) hβ ha',
      LftVar.closedIn_of_openLft (A := []) hβ hb'⟩

/-- The lifetimes outside the layout annotations are lifetimes of the value. -/
theorem Value.lifetimes_subset_allLifetimes (f : Value) :
    f.lifetimes ⊆ f.allLifetimes := by
  induction f using Value.induct with
  | symbolic => simp only [Value.lifetimes, Finset.empty_subset]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union ih₀ ih₁
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union
          (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc)
          (Finset.Subset.refl _)) ihf
  | resBorrow _ _ _ _ ihp ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp)
          (Finset.Subset.refl _)) ihf
  | lit => simp only [Value.lifetimes, Finset.empty_subset]
  | var => simp only [Value.lifetimes, Finset.empty_subset]
  | tuple fs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ih g hg hag)
  | mutBorrow β p c ihp ihc =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc
  | shrBorrow β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | mutLoan β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | shrLoan β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | box τ ih => simpa only [Value.lifetimes, Value.allLifetimes] using ih
  | adt U βs fs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      apply Finset.union_subset_union (Finset.Subset.refl _)
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ih g hg hag)
  | cons U n us fs ihu ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      intro a ha
      apply Finset.mem_union_right
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ihf g hg hag)
  | bot τ ih => simp only [Value.lifetimes, Finset.empty_subset]
  | fnPtr n C fs f ihs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      refine Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ?_) ih
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ihs g hg hag)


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

/-- `Γ ⊢ valid(τ)` ignores the layout annotations. -/
theorem Value.allValid_eraseLayout_iff :
    ∀ (τ : Value) {Γ : LftCtx}, τ.eraseLayout.AllValidLifetimes Γ ↔ τ.AllValidLifetimes Γ := by
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.eraseLayout]
  case var => intros; simp only [Value.eraseLayout]
  case symbolic => intros; simp only [Value.eraseLayout]
  case bot => intros; simp only [Value.eraseLayout, Value.AllValidLifetimes_bot]
  case tuple =>
    intro τs ih Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_tuple,
      List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_mutBorrow, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_shrBorrow, ih]
  case mutLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_mutLoan, ih]
  case shrLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_shrLoan, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_resLoan, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_resBorrow, ihp, ihf]
  case box => intro τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_box, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_ifThenElse, ih₀, ih₁]
  case adt =>
    intro T αs τs ih Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_adt,
      List.forall_mem_map]
    exact and_congr_right' (forall₂_congr fun τ hτ => ih τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_cons,
      List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) n
    have hfr' : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).eraseLayout.allLifetimes) := by
      refine hfr.mono fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Value.allLifetimes_eraseLayout _ x hx)
    constructor
    · intro h
      obtain ⟨hC, hτs, hτ⟩ := Value.AllValidLifetimes.fnPtr_forall
        (by simpa only [Value.eraseLayout] using h) (by simpa only [Value.eraseLayout] using hfr')
      rw [Value.AllValidLifetimes_fnPtr]
      refine ⟨βs, hfr, hC, ?_, ?_⟩
      · intro τ' hτ'
        exact ((ihop 0 (βs.map some)).1 τ' hτ').mp
          (by rw [Value.eraseLayout_openLft]; exact hτs _ (List.mem_map_of_mem hτ'))
      · exact ((ihop 0 (βs.map some)).2).mp (by rw [Value.eraseLayout_openLft]; exact hτ)
    · intro h
      obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall hfr
      simp only [Value.eraseLayout]
      rw [Value.AllValidLifetimes_fnPtr]
      refine ⟨βs, by simpa only [Value.eraseLayout] using hfr', hC, ?_, ?_⟩
      · intro x hx
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hx
        rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).1 τ₀ hτ₀).mpr (hτs τ₀ hτ₀)
      · rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).2).mpr hτ

/-- `Γ ⊢ valid(τ)` is monotone in the live lifetimes. -/
theorem Value.AllValidLifetimes.mono {Γ Γ' : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) {τ : Value} (h : τ.AllValidLifetimes Γ) :
    τ.AllValidLifetimes Γ' := by
  have hoptL : ∀ {Γ Γ' : LftCtx}, (∀ α, LftLive Γ α → LftLive Γ' α) →
      ∀ {α : Option Lifetime}, LftLiveOpt Γ α → LftLiveOpt Γ' α := by
    rintro Γ Γ' hmap (_ | a) h
    · trivial
    · exact hmap a h
  have hopt : ∀ {Γ Γ' : LftCtx}, (∀ α, LftLive Γ α → LftLive Γ' α) →
      ∀ {α : Option LftVar}, LftLiveOptV Γ α → LftLiveOptV Γ' α := by
    rintro Γ Γ' hmap α ⟨a, rfl, h⟩
    exact ⟨a, rfl, hoptL hmap h⟩
  revert Γ Γ'
  refine Value.induct_open (motive := fun τ => ∀ {Γ Γ' : LftCtx},
      (∀ α, LftLive Γ α → LftLive Γ' α) → τ.AllValidLifetimes Γ → τ.AllValidLifetimes Γ')
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit => intros; simp only [Value.AllValidLifetimes_lit]
  case var => intros; simp only [Value.AllValidLifetimes_var]
  case symbolic => intros; simp only [Value.AllValidLifetimes_symbolic]
  case bot => intros; simp only [Value.AllValidLifetimes_bot]
  case tuple =>
    intro τs ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_tuple] at h ⊢
    exact fun τ hτ => ih τ hτ hmap (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' hmap h
    rw [Value.AllValidLifetimes_mutBorrow] at h ⊢
    exact ⟨hopt hmap h.1, ihp hmap h.2.1, ihc hmap h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_shrBorrow] at h ⊢
    exact ⟨hopt hmap h.1, ih hmap h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_mutLoan] at h ⊢
    exact ⟨hopt hmap h.1, ih hmap h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_shrLoan] at h ⊢
    exact ⟨hopt hmap h.1, ih hmap h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' hmap h
    rw [Value.AllValidLifetimes_resLoan] at h ⊢
    exact ⟨hopt hmap h.1, hopt hmap h.2.1, ihp hmap h.2.2.1, ihc hmap h.2.2.2.1,
      ihf hmap h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' hmap h
    rw [Value.AllValidLifetimes_resBorrow] at h ⊢
    exact ⟨hopt hmap h.1, hopt hmap h.2.1, ihp hmap h.2.2.1, ihf hmap h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_box] at h ⊢
    exact ih hmap h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' hmap h
    rw [Value.AllValidLifetimes_ifThenElse] at h ⊢
    exact ⟨ih₀ hmap h.1, ih₁ hmap h.2⟩
  case adt =>
    intro T αs τs ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_adt] at h ⊢
    exact ⟨fun α hα => hopt hmap (h.1 α hα), fun τ hτ => ih τ hτ hmap (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' hmap h
    rw [Value.AllValidLifetimes_cons] at h ⊢
    exact fun υ hυ => ihυ υ hυ hmap (h υ hυ)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' hmap h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ'.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hmap' : ∀ α, LftLive (Γ.addLives βs) α → LftLive (Γ'.addLives βs) α := by
      intro α hα
      rcases LftLive.addLives_iff.mp hα with hα | hα
      · exact LftLive.addLives_iff.mpr (Or.inl (hmap α hα))
      · exact LftLive.addLives_iff.mpr (Or.inr hα)
    rw [Value.AllValidLifetimes_fnPtr]
    refine ⟨βs, hfr.mono Finset.subset_union_right, fun c hc => ?_, ?_,
      (ihop 0 (βs.map some)).2 hmap' hτ⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := hC c hc
      exact ⟨a, b, hab, hoptL hmap' ha, hoptL hmap' hb⟩
    · intro τ' hτ'
      exact (ihop 0 (βs.map some)).1 τ' hτ' hmap' (hτs τ' hτ')

/-- `Γ ⊢ valid(τ)` only reads the liveness of the lifetimes `lifetimes_nl(τ)`. -/
theorem Value.AllValidLifetimes.mono_on {Γ Γ' : LftCtx} {τ : Value}
    (hmap : ∀ α ∈ τ.lifetimes, LftLive Γ α → LftLive Γ' α) (h : τ.AllValidLifetimes Γ) :
    τ.AllValidLifetimes Γ' := by
  have hoptL : ∀ {Γ Γ' : LftCtx} {a : Option Lifetime},
      (∀ x, a = some x → LftLive Γ x → LftLive Γ' x) → LftLiveOpt Γ a → LftLiveOpt Γ' a := by
    rintro Γ Γ' (_ | x) hmap h
    · trivial
    · exact hmap x rfl h
  have hfree : ∀ x : Lifetime, x ∈ LftVar.freeLifetimes (LftVar.ofOpt (some x)) := by
    intro x
    simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?]
  have hopt : ∀ {Γ Γ' : LftCtx} {α : Option LftVar},
      (∀ x ∈ LftVar.freeLifetimes α, LftLive Γ x → LftLive Γ' x) →
      LftLiveOptV Γ α → LftLiveOptV Γ' α := by
    rintro Γ Γ' α hmap ⟨a, rfl, h⟩
    refine ⟨a, rfl, hoptL (fun x hx => hmap x ?_) h⟩
    subst hx
    exact hfree x
  revert Γ Γ'
  refine Value.induct_open (motive := fun τ => ∀ {Γ Γ' : LftCtx},
      (∀ α ∈ τ.lifetimes, LftLive Γ α → LftLive Γ' α) →
      τ.AllValidLifetimes Γ → τ.AllValidLifetimes Γ')
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit => intros; simp only [Value.AllValidLifetimes_lit]
  case var => intros; simp only [Value.AllValidLifetimes_var]
  case symbolic => intros; simp only [Value.AllValidLifetimes_symbolic]
  case bot => intros; simp only [Value.AllValidLifetimes_bot]
  case tuple =>
    intro τs ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_tuple] at h ⊢
    refine fun τ hτ => ih τ hτ (fun α hα => hmap α ?_) (h τ hτ)
    simp only [Value.lifetimes]
    exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hα⟩)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' hmap h
    rw [Value.AllValidLifetimes_mutBorrow] at h ⊢
    exact ⟨hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.1,
      ihp (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.1,
      ihc (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_shrBorrow] at h ⊢
    exact ⟨hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.1,
      ih (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_mutLoan] at h ⊢
    exact ⟨hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.1,
      ih (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_shrLoan] at h ⊢
    exact ⟨hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.1,
      ih (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' hmap h
    rw [Value.AllValidLifetimes_resLoan] at h ⊢
    exact ⟨hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.1,
      hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.1,
      ihp (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.2.1,
      ihc (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.2.2.1,
      ihf (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' hmap h
    rw [Value.AllValidLifetimes_resBorrow] at h ⊢
    exact ⟨hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.1,
      hopt (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.1,
      ihp (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.2.1,
      ihf (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_box] at h ⊢
    exact ih (fun x hx => hmap x (by simpa [Value.lifetimes] using hx)) h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' hmap h
    rw [Value.AllValidLifetimes_ifThenElse] at h ⊢
    exact ⟨ih₀ (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.1,
      ih₁ (fun x hx => hmap x (by simp [Value.lifetimes, hx])) h.2⟩
  case adt =>
    intro T αs τs ih Γ Γ' hmap h
    rw [Value.AllValidLifetimes_adt] at h ⊢
    refine ⟨fun α hα => hopt (fun x hx => hmap x ?_) (h.1 α hα),
      fun τ hτ => ih τ hτ (fun x hx => hmap x ?_) (h.2 τ hτ)⟩
    · simp only [Value.lifetimes]
      refine Finset.mem_union_left _ ?_
      simp only [LftVar.freeLifetimes] at hx
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨α, hα, by simpa using hx⟩
    · simp only [Value.lifetimes]
      exact Finset.mem_union_right _
        (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩))
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' hmap h
    rw [Value.AllValidLifetimes_cons] at h ⊢
    refine fun υ hυ => ihυ υ hυ (fun x hx => hmap x ?_) (h υ hυ)
    simp only [Value.lifetimes]
    exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨υ, hυ, hx⟩)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' hmap h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ'.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hmap' : ∀ α, α ∈ (Value.fnPtr n C τs τ).lifetimes ∨ α ∈ βs →
        LftLive (Γ.addLives βs) α → LftLive (Γ'.addLives βs) α := by
      intro α hm hα
      rcases LftLive.addLives_iff.mp hα with hα | hα
      · rcases hm with hm | hm
        · exact LftLive.addLives_iff.mpr (Or.inl (hmap α hm hα))
        · exact LftLive.addLives_iff.mpr (Or.inr hm)
      · exact LftLive.addLives_iff.mpr (Or.inr hα)
    have hbody : ∀ τ₀ : Value, (∀ x, x ∈ τ₀.lifetimes → x ∈ (Value.fnPtr n C τs τ).lifetimes) →
        ∀ x ∈ (τ₀.openLft 0 (βs.map some)).lifetimes,
          x ∈ (Value.fnPtr n C τs τ).lifetimes ∨ x ∈ βs := by
      intro τ₀ hsub x hx
      exact ((Value.mem_lifetimes_openLft βs τ₀ 0 x).2 hx).imp_left (hsub x)
    rw [Value.AllValidLifetimes_fnPtr]
    refine ⟨βs, hfr.mono Finset.subset_union_right, fun c hc => ?_, fun τ' hτ' => ?_, ?_⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := hC c hc
      have hC' : ∀ x, x ∈ LftVarConstraint.lifetimes C → x ∈ (Value.fnPtr n C τs τ).lifetimes := by
        intro x hx
        simp only [Value.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      simp only [LftVarConstraint.openBody, LftVarConstraint.openLft] at hc
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc
      simp only [LftVar.monadLift_eq_ofOpt, LftVarConstraint.mk.injEq] at hab
      have hend : ∀ (e : Option LftVar) (a : Option Lifetime),
          (∀ x, x ∈ LftVar.freeLifetimes e → x ∈ LftVarConstraint.lifetimes C) →
          e.bind (LftVar.openLft 0 (βs.map some)) = LftVar.ofOpt a →
          ∀ x, a = some x → x ∈ (Value.fnPtr n C τs τ).lifetimes ∨ x ∈ βs := by
        intro e a he heq x hx
        subst hx
        have hm := hfree x
        rw [← heq] at hm
        exact (LftVar.mem_freeLifetimes_openLft hm).imp_left fun h => hC' x (he x h)
      refine ⟨a, b, ?_, hoptL (fun x hx => hmap' x ?_) ha, hoptL (fun x hx => hmap' x ?_) hb⟩
      · simp only [LftVar.monadLift_eq_ofOpt, hab]
      · refine hend γ.shorter a (fun y hy => ?_) hab.1 x hx
        exact LftVarConstraint.mem_lifetimes_iff.mpr ⟨γ, hγ, Or.inl hy⟩
      · refine hend γ.longer b (fun y hy => ?_) hab.2 x hx
        exact LftVarConstraint.mem_lifetimes_iff.mpr ⟨γ, hγ, Or.inr hy⟩
    · refine (ihop 0 (βs.map some)).1 τ' hτ'
        (fun x hx => hmap' x (hbody τ' (fun y hy => ?_) x hx)) (hτs τ' hτ')
      simp only [Value.lifetimes]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ', hτ', hy⟩)))
    · refine (ihop 0 (βs.map some)).2
        (fun x hx => hmap' x (hbody τ (fun y hy => ?_) x hx)) hτ
      simp only [Value.lifetimes]
      exact Finset.mem_union_right _ hy

/-- Shifting a value with valid lifetimes keeps them valid. -/
theorem Value.AllValidLifetimes.shiftLft {Γ : LftCtx} {τ : Value} (h : τ.AllValidLifetimes Γ)
    (c : Nat) : (τ.shiftLft c).AllValidLifetimes Γ := by
  rw [← Value.allValid_eraseLayout_iff, Value.eraseLayout_shiftLft,
    Value.shiftLft_of_LC _ [] c (Value.AllValidLifetimes.closed_eraseLayout _ h) (Nat.zero_le _),
    Value.allValid_eraseLayout_iff]
  exact h

/-- `Value.AllValidLifetimes` implies liveness of every lifetime the value mentions. -/
theorem Value.lifetimes_allLive {Γ : LftCtx} :
    ∀ {τ : Value}, Value.AllValidLifetimes Γ τ →
      ∀ α ∈ τ.lifetimes, LftLive Γ α := by
  suffices h : ∀ (τ : Value) (Γ : LftCtx), Value.AllValidLifetimes Γ τ →
      ∀ α ∈ τ.lifetimes, LftLive Γ α from fun {τ} hv => h τ Γ hv
  have hfreeL : ∀ {Γ : LftCtx} {x : Option Lifetime}, LftLiveOpt Γ x →
      ∀ α ∈ LftVar.freeLifetimes (LftVar.ofOpt x), LftLive Γ α := by
    rintro Γ (_ | γ) hx α hα
    · simp at hα
    · simp only [LftVar.freeLifetimes_ofOpt, Option.toList_some, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hα
      subst hα
      exact hx
  have hfree : ∀ {Γ : LftCtx} {x : Option LftVar}, LftLiveOptV Γ x →
      ∀ α ∈ LftVar.freeLifetimes x, LftLive Γ α := by
    rintro Γ x ⟨a, rfl, hx⟩
    exact hfreeL hx
  have hlist : ∀ (Γ : LftCtx) (τs : List Value), (∀ τ ∈ τs, Value.AllValidLifetimes Γ τ →
      ∀ α ∈ τ.lifetimes, LftLive Γ α) → (∀ τ ∈ τs, Value.AllValidLifetimes Γ τ) →
      ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, LftLive Γ α := by
    intro Γ τs ih h α hα
    obtain ⟨τ, hτ, hα⟩ := (Values.mem_foldl_lifetimes_iff.mp hα).resolve_left
      (Finset.notMem_empty α)
    exact ih τ hτ (h τ hτ) α hα
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ _ α hα; simp [Value.lifetimes] at hα
  case var => intro _ _ _ α hα; simp [Value.lifetimes] at hα
  case symbolic => intro _ _ _ _ α hα; simp [Value.lifetimes] at hα
  case bot => intro _ _ _ _ α hα; simp [Value.lifetimes] at hα
  case tuple =>
    intro τs ih Γ h α hα
    rw [Value.AllValidLifetimes_tuple] at h
    simp only [Value.lifetimes] at hα
    exact hlist Γ τs (fun τ hτ => ih τ hτ Γ) h α hα
  case mutBorrow =>
    intro x p c ihp ihc Γ h α hα
    rw [Value.AllValidLifetimes_mutBorrow] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with (hα | hα) | hα
    · exact hfree h.1 α hα
    · exact ihp Γ h.2.1 α hα
    · exact ihc Γ h.2.2 α hα
  case shrBorrow =>
    intro x τ ih Γ h α hα
    rw [Value.AllValidLifetimes_shrBorrow] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with hα | hα
    · exact hfree h.1 α hα
    · exact ih Γ h.2 α hα
  case mutLoan =>
    intro x τ ih Γ h α hα
    rw [Value.AllValidLifetimes_mutLoan] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with hα | hα
    · exact hfree h.1 α hα
    · exact ih Γ h.2 α hα
  case shrLoan =>
    intro x τ ih Γ h α hα
    rw [Value.AllValidLifetimes_shrLoan] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with hα | hα
    · exact hfree h.1 α hα
    · exact ih Γ h.2 α hα
  case resBorrow =>
    intro x p y f ihp ihf Γ h α hα
    rw [Value.AllValidLifetimes_resBorrow] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with ((hα | hα) | hα) | hα
    · exact hfree h.1 α hα
    · exact ihp Γ h.2.2.1 α hα
    · exact hfree h.2.1 α hα
    · exact ihf Γ h.2.2.2 α hα
  case resLoan =>
    intro x p c y f ihp ihc ihf Γ h α hα
    rw [Value.AllValidLifetimes_resLoan] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with (((hα | hα) | hα) | hα) | hα
    · exact hfree h.1 α hα
    · exact ihp Γ h.2.2.1 α hα
    · exact ihc Γ h.2.2.2.1 α hα
    · exact hfree h.2.1 α hα
    · exact ihf Γ h.2.2.2.2 α hα
  case box =>
    intro τ ih Γ h α hα
    rw [Value.AllValidLifetimes_box] at h
    simp only [Value.lifetimes] at hα
    exact ih Γ h α hα
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h α hα
    rw [Value.AllValidLifetimes_ifThenElse] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with hα | hα
    · exact ih₀ Γ h.1 α hα
    · exact ih₁ Γ h.2 α hα
  case adt =>
    intro T αs τs ih Γ h α hα
    rw [Value.AllValidLifetimes_adt] at h
    simp only [Value.lifetimes, Finset.mem_union] at hα
    rcases hα with hα | hα
    · simp only [List.mem_toFinset, List.mem_flatMap] at hα
      obtain ⟨x, hx, hm⟩ := hα
      exact hfree (h.1 x hx) α (by simpa [LftVar.freeLifetimes] using hm)
    · exact hlist Γ τs (fun τ hτ => ih τ hτ Γ) h.2 α hα
  case cons =>
    intro T n τs υs _ ihυ Γ h α hα
    rw [Value.AllValidLifetimes_cons] at h
    simp only [Value.lifetimes] at hα
    exact hlist Γ υs (fun τ hτ => ihυ τ hτ Γ) h α hα
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h α hα
    rw [Value.AllValidLifetimes_fnPtr] at h
    obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
    have hαβ : α ∉ βs := fun hαβ => hfr.not_mem hαβ (Finset.mem_union_right _
      ((Value.lifetimes_subset_allLifetimes _) hα))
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
      exact hback ((ihop 0 (βs.map some)).1 τ' hτ' _ (hτs _ hτ') α
        ((Value.mem_lifetimes_openLft βs τ' 0 α).1 hα))
    · exact hback ((ihop 0 (βs.map some)).2 _ hτ α ((Value.mem_lifetimes_openLft βs τ 0 α).1 hα))

/-- A locally closed value whose free lifetimes are all live has valid lifetimes. -/
theorem Value.allLive_of_lifetimes {Γ : LftCtx} :
    ∀ (τ : Value), τ.Closed → (∀ α ∈ τ.lifetimes, LftLive Γ α) →
      Value.AllValidLifetimes Γ τ := by
  suffices h : ∀ (τ : Value) (Γ : LftCtx), τ.Closed → (∀ α ∈ τ.lifetimes, LftLive Γ α) →
      Value.AllValidLifetimes Γ τ from fun τ => h τ Γ
  have hopt : ∀ {Γ : LftCtx} {x : Option LftVar}, LftVar.ClosedIn [] x →
      (∀ α ∈ LftVar.freeLifetimes x, LftLive Γ α) → LftLiveOptV Γ x := by
    rintro Γ (_ | ⟨γ⟩ | ⟨d, i⟩) hc hx
    · exact LftLiveOptV_none
    · exact LftLiveOptV_free.mpr (hx γ (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
    · simp [LftVar.ClosedIn] at hc
  have hlist : ∀ (Γ : LftCtx) (τs : List Value), (∀ τ ∈ τs, τ.Closed →
      (∀ α ∈ τ.lifetimes, LftLive Γ α) → Value.AllValidLifetimes Γ τ) →
      Values.ClosedIn [] τs → (∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, LftLive Γ α) →
      Values.AllValidLifetimes Γ τs := by
    intro Γ τs ih hc hl
    rw [Values.LC_iff] at hc
    exact fun τ hτ => ih τ hτ (hc τ hτ) fun α hα =>
      hl α (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hα⟩))
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.AllValidLifetimes_lit]
  case var => intros; simp only [Value.AllValidLifetimes_var]
  case symbolic => intros; simp only [Value.AllValidLifetimes_symbolic]
  case bot => intros; simp only [Value.AllValidLifetimes_bot]
  case tuple =>
    intro τs ih Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes] at hl
    rw [Value.AllValidLifetimes_tuple]
    exact hlist Γ τs (fun τ hτ => ih τ hτ Γ) hc hl
  case mutBorrow =>
    intro x p c ihp ihc Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_mutBorrow]
    exact ⟨hopt hc.1 fun α hα => hl α (Or.inl (Or.inl hα)),
      ihp Γ hc.2.1 fun α hα => hl α (Or.inl (Or.inr hα)),
      ihc Γ hc.2.2 fun α hα => hl α (Or.inr hα)⟩
  case shrBorrow =>
    intro x τ ih Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_shrBorrow]
    exact ⟨hopt hc.1 fun α hα => hl α (Or.inl hα), ih Γ hc.2 fun α hα => hl α (Or.inr hα)⟩
  case mutLoan =>
    intro x τ ih Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_mutLoan]
    exact ⟨hopt hc.1 fun α hα => hl α (Or.inl hα), ih Γ hc.2 fun α hα => hl α (Or.inr hα)⟩
  case shrLoan =>
    intro x τ ih Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_shrLoan]
    exact ⟨hopt hc.1 fun α hα => hl α (Or.inl hα), ih Γ hc.2 fun α hα => hl α (Or.inr hα)⟩
  case resBorrow =>
    intro x p y f ihp ihf Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_resBorrow]
    exact ⟨hopt hc.1 fun α hα => hl α (Or.inl (Or.inl (Or.inl hα))),
      hopt hc.2.2.1 fun α hα => hl α (Or.inl (Or.inr hα)),
      ihp Γ hc.2.1 fun α hα => hl α (Or.inl (Or.inl (Or.inr hα))),
      ihf Γ hc.2.2.2 fun α hα => hl α (Or.inr hα)⟩
  case resLoan =>
    intro x p c y f ihp ihc ihf Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_resLoan]
    exact ⟨hopt hc.1 fun α hα => hl α (Or.inl (Or.inl (Or.inl (Or.inl hα)))),
      hopt hc.2.2.2.1 fun α hα => hl α (Or.inl (Or.inr hα)),
      ihp Γ hc.2.1 fun α hα => hl α (Or.inl (Or.inl (Or.inl (Or.inr hα)))),
      ihc Γ hc.2.2.1 fun α hα => hl α (Or.inl (Or.inl (Or.inr hα))),
      ihf Γ hc.2.2.2.2 fun α hα => hl α (Or.inr hα)⟩
  case box =>
    intro τ ih Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes] at hl
    rw [Value.AllValidLifetimes_box]
    exact ih Γ hc hl
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_ifThenElse]
    exact ⟨ih₀ Γ hc.1 fun α hα => hl α (Or.inl hα), ih₁ Γ hc.2 fun α hα => hl α (Or.inr hα)⟩
  case adt =>
    intro T αs τs ih Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    rw [Value.AllValidLifetimes_adt]
    refine ⟨fun x hx => hopt (hc.1 x hx) fun α hα => hl α (Or.inl ?_),
      hlist Γ τs (fun τ hτ => ih τ hτ Γ) hc.2 fun α hα => hl α (Or.inr hα)⟩
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨x, hx, by simpa [LftVar.freeLifetimes] using hα⟩
  case cons =>
    intro T n τs υs _ ihυ Γ hc hl
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.lifetimes] at hl
    rw [Value.AllValidLifetimes_cons]
    exact hlist Γ υs (fun τ hτ => ihυ τ hτ Γ) hc.2 hl
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ hc hl
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.lifetimes, Finset.mem_union] at hl
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) n
    have hβ : (βs.map some).length = n := by simp [hfr.1]
    have hlive : ∀ α, α ∈ βs ∨ LftLive Γ α → LftLive (Γ.addLives βs) α := fun α h =>
      LftLive.addLives_iff.mpr (h.symm)
    rw [Value.AllValidLifetimes_fnPtr]
    refine ⟨βs, hfr, fun c hc' => ?_, ?_, ?_⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      have hend : ∀ x : Option LftVar, LftVar.ClosedIn [n] x →
          (∀ α ∈ LftVar.freeLifetimes x, LftLive Γ α) →
          LftLiveOptV (Γ.addLives βs) (x.bind (LftVar.openLft 0 (βs.map some))) := by
        intro x hx hxl
        refine hopt (LftVar.LC_openLft (A := []) hβ hx) fun α hα => ?_
        rcases LftVar.mem_freeLifetimes_openLft hα with hα | hα
        · exact hlive α (Or.inr (hxl α hα))
        · exact hlive α (Or.inl hα)
      obtain ⟨a, ha, hla⟩ := hend _ (hc.1 c₀ hc₀).1 fun α hα => hl α (Or.inl (Or.inl
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hα⟩)))
      obtain ⟨b, hb, hlb⟩ := hend _ (hc.1 c₀ hc₀).2 fun α hα => hl α (Or.inl (Or.inl
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hα⟩)))
      refine ⟨a, b, ?_, hla, hlb⟩
      simp only [ha, hb, LftVar.monadLift_eq_ofOpt]
    · intro τ' hτ'
      refine (ihop 0 (βs.map some)).1 τ' hτ' _ (Value.LC_openLft hβ τ' [] (hc.2.1 τ' hτ'))
        fun α hα => ?_
      rcases (Value.mem_lifetimes_openLft βs τ' 0 α).2 hα with hα | hα
      · exact hlive α (Or.inr (hl α (Or.inl (Or.inr
          (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ', hτ', hα⟩))))))
      · exact hlive α (Or.inl hα)
    · refine (ihop 0 (βs.map some)).2 _ (Value.LC_openLft hβ τ [] hc.2.2) fun α hα => ?_
      rcases (Value.mem_lifetimes_openLft βs τ 0 α).2 hα with hα | hα
      · exact hlive α (Or.inr (hl α (Or.inr hα)))
      · exact hlive α (Or.inl hα)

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
