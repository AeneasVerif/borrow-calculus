/-
  BorrowCheck.BC.Proofs.HR.VarianceOpen — well-formed variance survives opening
  a function-pointer binder.

  When the binder of a function pointer occurring in a declared type of `T_d` is
  opened with fresh lifetimes `β⃗`, the opened body is a declared type of the
  extension `T_d.extendLfts β⃗` (`HR/DeclExtend.lean`), where the `β⃗` are binders
  of invariant variance: a bound lifetime of `T_d`'s declared type is accepted by
  `wf_var_lft` at every polarity, and so is its opened image. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.TyVars

@[expose] public section

namespace BorrowCheck.BC

/-- The declared binders of `T_d` keep their position in the extension. -/
theorem TypeDecl.extendLfts_getElem_left {T_d : TypeDecl} {βs : List Lifetime} {i : Nat}
    (hi : i < T_d.lifetimes.length) :
    ∃ hi' : i < (T_d.extendLfts βs).lifetimes.length,
      (T_d.extendLfts βs).lifetimes[i] = T_d.lifetimes[i] :=
  ⟨by simp [TypeDecl.extendLfts]; omega,
    by simp only [TypeDecl.extendLfts]; exact List.getElem_append_left hi⟩


/-- A fresh lifetime of the extension is accepted by `wf_var_lft` at every
    polarity: it is declared invariant. -/
theorem WfVarLft.extendLfts_fresh {T_d : TypeDecl} {βs : List Lifetime} {i : Nat}
    (hi : i < βs.length) (q : Variance) :
    WfVarLft (T_d.extendLfts βs) (some (.free βs[i])) q := by
  refine .inr ⟨T_d.lifetimes.length + i, by simp [TypeDecl.extendLfts, hi], ?_, ?_⟩
  · simp [TypeDecl.extendLfts, List.getElem_append_right]
  · simp only [TypeDecl.extendLfts, Nat.le_add_right, List.getElem_append_right,
      Nat.add_sub_cancel_left, List.getElem_map]
    trivial


/-- Opening at nonempty lifetimes never yields `∅`. -/
theorem LftVar.openLft_map_some_isSome (k : Nat) (βs : List Lifetime) (ℓ : LftVar) :
    ∃ ℓ', (some ℓ).bind (LftVar.openLft k (βs.map some)) = some ℓ' := by
  rcases ℓ with a | ⟨d, i⟩
  · exact ⟨_, rfl⟩
  · by_cases hd : d = k
    · cases hi : βs[i]? with
      | none => exact ⟨.bound ⟨d, i⟩, by simp [LftVar.openLft, hd, hi]⟩
      | some β => exact ⟨.free β, by simp [LftVar.openLft, hd, hi, LftVar.ofOpt]⟩
    · exact ⟨.bound ⟨d, i⟩, by simp [LftVar.openLft, hd]⟩


/-- Opening does not change the type variables. -/
theorem Value.tyvars_openLft (βs : List (Option Lifetime)) :
    ∀ v : Value, ∀ k : Nat, (v.openLft k βs).tyvars = v.tyvars := by
  have hlist : ∀ {vs : List Value}, (∀ v ∈ vs, ∀ k : Nat, (v.openLft k βs).tyvars = v.tyvars) →
      ∀ k : Nat, (vs.map (Value.openLft k βs)).foldl (fun acc τ => acc ∪ τ.tyvars) ∅ =
        vs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ := by
    intro vs ih k
    ext x
    simp only [foldl_union_mem, List.mem_map]
    constructor
    · rintro (hx | ⟨τ, ⟨v, hv, rfl⟩, hx⟩)
      · exact .inl hx
      · exact .inr ⟨v, hv, by rwa [ih v hv k] at hx⟩
    · rintro (hx | ⟨v, hv, hx⟩)
      · exact .inl hx
      · exact .inr ⟨_, ⟨v, hv, rfl⟩, by rwa [ih v hv k]⟩
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _; simp only [Value.openLft]
  case var => intro _ _; simp only [Value.openLft]
  case tuple => intro _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case mutBorrow => intro _ _ _ ihp ihc k; simp only [Value.openLft, Value.tyvars, ihp, ihc]
  case shrBorrow => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case mutLoan => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case shrLoan => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf k; simp only [Value.openLft, Value.tyvars, ihp, ihc, ihf]
  case resBorrow => intro _ _ _ _ ihp ihf k; simp only [Value.openLft, Value.tyvars, ihp, ihf]
  case box => intro _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case adt => intro _ _ _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case cons => intro _ _ _ _ _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case bot => intro _ _ _; simp only [Value.openLft, Value.tyvars]
  case fnPtr =>
    intro _ _ _ _ ihs ih k
    simp only [Value.openLft, Value.tyvars, ih, hlist ihs (k + 1)]
  case symbolic => intro _ _ _; simp only [Value.openLft]
  case ifThenElse => intro _ _ _ ih₀ ih₁ k; simp only [Value.openLft, Value.tyvars, ih₀, ih₁]

/-- Opening at nonempty lifetimes introduces no empty lifetime. -/
theorem Value.noEmptyLifetime_openLft (βs : List Lifetime) :
    ∀ v : Value, ∀ k : Nat, v.noEmptyLifetime →
      (v.openLft k (βs.map some)).noEmptyLifetime := by
  have hne : ∀ k (α : Option LftVar), α ≠ none →
      α.bind (LftVar.openLft k (βs.map some)) ≠ none := by
    intro k α hα
    rcases α with _ | ℓ
    · exact absurd rfl hα
    · obtain ⟨ℓ', he⟩ := LftVar.openLft_map_some_isSome k βs ℓ
      rw [he]
      exact Option.some_ne_none ℓ'
  have hlist : ∀ {vs : List Value}, (∀ v ∈ vs, ∀ k : Nat, v.noEmptyLifetime →
      (v.openLft k (βs.map some)).noEmptyLifetime) → ∀ k : Nat,
      (∀ v ∈ vs, v.noEmptyLifetime) →
      ∀ v ∈ vs.map (Value.openLft k (βs.map some)), v.noEmptyLifetime := by
    intro vs ih k h v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ih w hw k (h w hw)
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ _; simp only [Value.openLft, Value.noEmptyLifetime]
  case var => intro _ _ _; simp only [Value.openLft, Value.noEmptyLifetime]
  case tuple =>
    intro _ ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact hlist ih k h
  case mutBorrow =>
    intro _ _ _ ihp ihc k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨hne k _ h.1, ihp k h.2.1, ihc k h.2.2⟩
  case shrBorrow =>
    intro _ _ ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨hne k _ h.1, ih k h.2⟩
  case mutLoan =>
    intro _ _ ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨hne k _ h.1, ih k h.2⟩
  case shrLoan =>
    intro _ _ ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨hne k _ h.1, ih k h.2⟩
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨hne k _ h.1, hne k _ h.2.1, ihp k h.2.2.1, ihc k h.2.2.2.1, ihf k h.2.2.2.2⟩
  case resBorrow =>
    intro _ _ _ _ ihp ihf k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨hne k _ h.1, hne k _ h.2.1, ihp k h.2.2.1, ihf k h.2.2.2⟩
  case box =>
    intro _ ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ih k h
  case adt =>
    intro _ _ _ ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    refine ⟨fun α hα => ?_, hlist ih k h.2⟩
    obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
    exact hne k _ (h.1 α₀ hα₀)
  case cons =>
    intro _ _ _ _ ih ihυ k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨hlist ih k h.1, hlist ihυ k h.2⟩
  case bot =>
    intro _ ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ih k h
  case fnPtr =>
    intro _ _ _ _ ihs ih k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    refine ⟨fun c hc => ?_, hlist ihs (k + 1) h.2.1, ih (k + 1) h.2.2⟩
    simp only [LftVarConstraint.openLft, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨hne (k + 1) _ (h.1 c₀ hc₀).1, hne (k + 1) _ (h.1 c₀ hc₀).2⟩
  case symbolic => intro _ _ _ _; simp only [Value.openLft, Value.noEmptyLifetime]
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ k h
    simp only [Value.openLft, Value.noEmptyLifetime] at h ⊢
    exact ⟨ih₀ k h.1, ih₁ k h.2⟩

end BorrowCheck.BC

end
