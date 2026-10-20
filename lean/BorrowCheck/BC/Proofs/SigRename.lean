/-
  BorrowCheck.BC.Proofs.SigRename — closing binders and instantiated
  signatures under lifetime renamings.

  * `Value.closeLft_substLifetimes`: closing commutes with an injective renaming;
  * `FunDecl.sig_substLifetimes`: the instantiated signature `sig(β⃗, κ?⃗, τ⃗)`
    commutes with an injective renaming;
  * `FunDecl.sig_rename_fresh`: the fresh lifetimes `β⃗` bound by a signature can
    be exchanged for any other fresh choice, the lifetime arguments being renamed
    accordingly.
-/
module

public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-! ### Closing commutes with injective renamings -/

theorem List.idxOf?_map_of_injective {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (βs : List Lifetime) (a : Lifetime) : (βs.map σ).idxOf? (σ a) = βs.idxOf? a := by
  induction βs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.idxOf?_cons, ih, beq_iff_eq, hσ.eq_iff]

theorem LftVar.closeLft_rename {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (k : Nat) (βs : List Lifetime) (a : LftVar) :
    (LftVar.closeLft k βs a).rename σ = LftVar.closeLft k (βs.map σ) (a.rename σ) := by
  cases a with
  | free α =>
      simp only [LftVar.closeLft, LftVar.rename, List.idxOf?_map_of_injective hσ]
      cases βs.idxOf? α <;> rfl
  | bound b => rfl

theorem LftVarConstraint.closeLft_substLifetimes {σ : Lifetime → Lifetime}
    (hσ : Function.Injective σ) (k : Nat) (βs : List Lifetime) (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes σ (LftVarConstraint.closeLft k βs C) =
      LftVarConstraint.closeLft k (βs.map σ) (LftVarConstraint.substLifetimes σ C) := by
  simp only [LftVarConstraint.substLifetimes, LftVarConstraint.closeLft, List.map_map,
    Function.comp_def, Option.map_map]
  refine List.map_congr_left (fun c _ => ?_)
  simp only [LftVar.closeLft_rename hσ]

theorem Value.closeLft_substLifetimes {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (βs : List Lifetime) (τ : Value) :
    ∀ k, (τ.closeLft k βs).substLifetimes σ = (τ.substLifetimes σ).closeLft k (βs.map σ) := by
  have hopt : ∀ k (a : Option LftVar),
      (a.map (LftVar.closeLft k βs)).map (LftVar.rename σ) =
        (a.map (LftVar.rename σ)).map (LftVar.closeLft k (βs.map σ)) := by
    intro k a
    cases a with
    | none => rfl
    | some a => simp only [Option.map_some, LftVar.closeLft_rename hσ]
  have hlist : ∀ (τs : List Value),
      (∀ τ ∈ τs, ∀ k, (τ.closeLft k βs).substLifetimes σ =
        (τ.substLifetimes σ).closeLft k (βs.map σ)) →
      ∀ k, (τs.map (Value.closeLft k βs)).map (Value.substLifetimes σ) =
        (τs.map (Value.substLifetimes σ)).map (Value.closeLft k (βs.map σ)) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.closeLft, Value.substLifetimes]
  | tuple τs ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ihp, ihc]
  | shrBorrow α τ ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ih]
  | mutLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ih]
  | shrLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ihp, ihf]
  | box τ ih => intro k; simp only [Value.closeLft, Value.substLifetimes, ih]
  | bot τ ih => intro k; simp only [Value.closeLft, Value.substLifetimes, ih]
  | adt T αs τs ih =>
      intro k
      simp only [Value.closeLft, Value.substLifetimes, hlist τs ih k, List.map_map,
        Function.comp_def, hopt]
  | cons T n τs υs ihτ ihυ =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hlist τs ihτ k, hlist υs ihυ k]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Value.closeLft, Value.substLifetimes_fnPtr, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.closeLft_substLifetimes hσ]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, ih₀, ih₁]

theorem Value.closeBody_substLifetimes {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (βs : List Lifetime) (τ : Value) :
    (τ.closeBody βs).substLifetimes σ = (τ.substLifetimes σ).closeBody (βs.map σ) :=
  Value.closeLft_substLifetimes hσ βs τ 0

/-! ### Closing introduces no lifetime -/

theorem LftVar.not_mem_freeLifetimes_closeLft_of {k : Nat} {βs : List Lifetime} {x : Lifetime}
    {a : Option LftVar} (h : x ∉ LftVar.freeLifetimes a) :
    x ∉ LftVar.freeLifetimes (a.map (LftVar.closeLft k βs)) := by
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.freeLifetimes, LftVar.toFree?]
  · simp only [Option.map_some, LftVar.closeLft]
    rcases βs.idxOf? γ with _ | i
    · exact h
    · simp [LftVar.freeLifetimes, LftVar.toFree?]
  · simp [LftVar.closeLft, LftVar.freeLifetimes, LftVar.toFree?]

theorem LftVarConstraint.not_mem_lifetimes_closeLft_of {k : Nat} {βs : List Lifetime}
    {x : Lifetime} {C : List LftVarConstraint} (h : x ∉ LftVarConstraint.lifetimes C) :
    x ∉ LftVarConstraint.lifetimes (LftVarConstraint.closeLft k βs C) := by
  intro hx
  obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hx
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rcases hm with hm | hm
  · exact LftVar.not_mem_freeLifetimes_closeLft_of (fun h' => h
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl h'⟩)) hm
  · exact LftVar.not_mem_freeLifetimes_closeLft_of (fun h' => h
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr h'⟩)) hm

/-- Closing at `β⃗` introduces no lifetime. -/
theorem Value.not_mem_allLifetimes_closeLft_of {βs : List Lifetime} {x : Lifetime}
    (τ : Value) : x ∉ τ.allLifetimes → ∀ k, x ∉ (τ.closeLft k βs).allLifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, x ∉ τ.allLifetimes →
      ∀ k, x ∉ (τ.closeLft k βs).allLifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ →
      ∀ k, x ∉ (τs.map (Value.closeLft k βs)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih h k hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, h'⟩)))
      k hxτ
  have hl := fun k (a : Option LftVar) (h : x ∉ LftVar.freeLifetimes a) =>
    LftVar.not_mem_freeLifetimes_closeLft_of (k := k) (βs := βs) h
  induction τ using Value.induct with
  | lit | var | symbolic => intro _ k; simp [Value.closeLft, Value.allLifetimes]
  | tuple τs ih =>
      intro h k; simp only [Value.closeLft, Value.allLifetimes] at h ⊢; exact hlist τs ih h k
  | mutBorrow α p c ihp ihc =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨hl k α h.1.1, ihp h.1.2 k⟩, ihc h.2 k⟩
  | shrBorrow α τ ih =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨hl k α h.1, ih h.2 k⟩
  | mutLoan α τ ih =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨hl k α h.1, ih h.2 k⟩
  | shrLoan α τ ih =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨hl k α h.1, ih h.2 k⟩
  | resLoan α p c β' f ihp ihc ihf =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨⟨⟨hl k α h.1.1.1.1, ihp h.1.1.1.2 k⟩, ihc h.1.1.2 k⟩, hl k β' h.1.2⟩, ihf h.2 k⟩
  | resBorrow α p β' f ihp ihf =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨⟨hl k α h.1.1.1, ihp h.1.1.2 k⟩, hl k β' h.1.2⟩, ihf h.2 k⟩
  | box τ ih =>
      intro h k; simp only [Value.closeLft, Value.allLifetimes] at h ⊢; exact ih h k
  | bot τ ih =>
      intro h k; simp only [Value.closeLft, Value.allLifetimes] at h ⊢; exact ih h k
  | adt T αs τs ih =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2 k⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hl k a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨hlist τs ihτ h.1 k, hlist υs ihυ h.2 k⟩
  | fnPtr n C τs τ ihs ih =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨LftVarConstraint.not_mem_lifetimes_closeLft_of h.1.1, hlist τs ihs h.1.2 (k + 1)⟩,
        ih h.2 (k + 1)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h k
      simp only [Value.closeLft, Value.allLifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨ih₀ h.1 k, ih₁ h.2 k⟩

/-! ### Instantiation introduces no new lifetime (all positions) -/

/-- A free lifetime of an optional lifetime of a type. -/
private theorem LftVar.rename_eq_self_of_not_mem {σ : Lifetime → Lifetime} {a : Option LftVar}
    (h : ∀ x ∈ LftVar.freeLifetimes a, σ x = x) : a.map (LftVar.rename σ) = a := by
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · simp only [Option.map_some, LftVar.rename, Option.some.injEq, LftVar.free.injEq]
    exact h γ (by simp [LftVar.freeLifetimes, LftVar.toFree?])
  · rfl

/-- **Instantiation introduces no new lifetime**, layout annotations included:
    a lifetime of `σ(τ)` is a free lifetime of the lifetime arguments or a lifetime
    of the type arguments. -/
theorem Value.not_mem_allLifetimes_substDecl {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Value} {b : Lifetime} (τ : Value)
    (hα : ∀ α ∈ αs, b ∉ LftVar.freeLifetimes α) (hτ : ∀ v ∈ τs, b ∉ v.allLifetimes) :
    b ∉ (τ.substDecl T_d αs τs).allLifetimes := by
  classical
  intro hb
  set x := τ.substDecl T_d αs τs with hx
  let F : Finset Lifetime := x.allLifetimes ∪ {b} ∪
    αs.toFinset.biUnion LftVar.freeLifetimes ∪ τs.toFinset.biUnion Value.allLifetimes
  obtain ⟨γs, hlen, -, hγ⟩ := Lifetime.exists_fresh_list F 1
  obtain ⟨γ, rfl⟩ : ∃ γ, γs = [γ] := by
    match γs, hlen with
    | [γ], _ => exact ⟨γ, rfl⟩
  have hγF : γ ∉ F := hγ γ (List.mem_singleton_self γ)
  have hmemα : ∀ α ∈ αs, ∀ y ∈ LftVar.freeLifetimes α,
      y ∈ αs.toFinset.biUnion LftVar.freeLifetimes :=
    fun α hα y hy => Finset.mem_biUnion.mpr ⟨α, List.mem_toFinset.mpr hα, hy⟩
  have hmemτ : ∀ v ∈ τs, ∀ y ∈ v.allLifetimes, y ∈ τs.toFinset.biUnion Value.allLifetimes :=
    fun v hv y hy => Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, hy⟩
  have hγb : γ ≠ b := fun h => hγF (by simp [F, h])
  let ρ := Equiv.swap b γ
  have hfix : ∀ y, y ≠ b → y ≠ γ → ρ y = y := fun y h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hαs : αs.map (Option.map (LftVar.rename ρ)) = αs := by
    refine (List.map_congr_left (fun α hαm => LftVar.rename_eq_self_of_not_mem
      (fun y hy => hfix y (fun h => hα α hαm (h ▸ hy)) (fun h => hγF ?_)))).trans (List.map_id _)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hmemα α hαm y hy))
  have hτs : τs.map (Value.substLifetimes ρ) = τs := by
    refine (List.map_congr_left (fun v hv => Value.substLifetimes_eq_self
      (fun y hy => hfix y (fun h => hτ v hv (h ▸ hy)) (fun h => hγF ?_)))).trans (List.map_id _)
    exact Finset.mem_union_right _ (h ▸ hmemτ v hv y hy)
  have hxρ : x.substLifetimes ρ = x := by
    rw [hx, Value.substDecl_substLifetimes, hαs, hτs]
  have himg := Value.allLifetimes_substLifetimes ρ x
  rw [hxρ] at himg
  have : γ ∈ x.allLifetimes := by
    rw [himg]
    exact Finset.mem_image.mpr ⟨b, hb, Equiv.swap_apply_left b γ⟩
  exact hγF (by simp [F, this])

/-! ### Instantiated signatures under renamings -/

theorem LftOptConstraint.toVar_substLifetimes (σ : Lifetime → Lifetime)
    (C : List LftOptConstraint) :
    LftVarConstraint.substLifetimes σ (C.map LftOptConstraint.toVar) =
      (LftOptConstraint.substLifetimes σ C).map LftOptConstraint.toVar := by
  simp only [LftVarConstraint.substLifetimes, LftOptConstraint.substLifetimes, List.map_map]
  refine List.map_congr_left (fun c _ => ?_)
  rcases c with ⟨a, b⟩
  rcases a with _ | a <;> rcases b with _ | b <;> rfl

theorem FunDecl.instConstraints_substLifetimes (σ : Lifetime → Lifetime) (f_d : FunDecl)
    (αs : List (Option Lifetime)) :
    LftOptConstraint.substLifetimes σ (f_d.instConstraints αs) =
      f_d.instConstraints (αs.map (Option.map σ)) := by
  simp only [LftOptConstraint.substLifetimes, FunDecl.instConstraints, List.map_map,
    Function.comp_def]
  refine List.map_congr_left (fun c _ => ?_)
  rw [TypeDecl.lftArg_map (f := Option.map σ) rfl, TypeDecl.lftArg_map (f := Option.map σ) rfl]

@[simp] private theorem ofOpt_rename (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    (LftVar.ofOpt a).map (LftVar.rename σ) = LftVar.ofOpt (a.map σ) := by
  rcases a with _ | a <;> rfl

private theorem ofOpt_map_rename (σ : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (Option.map (LftVar.rename σ)) =
      (αs.map (Option.map σ)).map LftVar.ofOpt := by
  simp only [List.map_map]
  refine List.map_congr_left (fun a _ => ?_)
  rcases a with _ | a <;> rfl

/-- **The instantiated signature commutes with an injective renaming.** -/
theorem FunDecl.sig_substLifetimes {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
    (f_d : FunDecl) (γs : List Lifetime) (αs : List (Option Lifetime)) (τs : List Value) :
    (f_d.sig γs αs τs).substLifetimes σ =
      f_d.sig (γs.map σ) (αs.map (Option.map σ)) (τs.map (Value.substLifetimes σ)) := by
  simp only [FunDecl.sig, Value.substLifetimes_fnPtr, List.length_map, LftOptConstraint.closeBody,
    LftVarConstraint.closeBody, LftVarConstraint.closeLft_substLifetimes hσ,
    LftOptConstraint.toVar_substLifetimes, FunDecl.instConstraints_substLifetimes, List.map_map,
    Function.comp_def, Value.closeBody_substLifetimes hσ, Value.substDecl_substLifetimes,
    ofOpt_rename]

/-- A lifetime of an instantiated signature is not bound by it, and is a lifetime
    argument or a lifetime of the type arguments. -/
theorem FunDecl.not_mem_allLifetimes_sig (f_d : FunDecl) (γs : List Lifetime)
    (αs : List (Option Lifetime)) (τs : List Value) {b : Lifetime}
    (h : b ∈ γs ∨ (some b ∉ αs ∧ ∀ v ∈ τs, b ∉ v.allLifetimes)) :
    b ∉ (f_d.sig γs αs τs).allLifetimes := by
  have hval : ∀ τ : Value, b ∉ ((τ.substDecl f_d.binders (αs.map LftVar.ofOpt) τs).closeBody γs).allLifetimes := by
    intro τ
    rcases h with hb | ⟨hα, hτ⟩
    · exact Value.not_mem_allLifetimes_closeLft hb _ 0
    · refine Value.not_mem_allLifetimes_closeLft_of _ ?_ 0
      refine Value.not_mem_allLifetimes_substDecl τ (fun α hαm hb => ?_) hτ
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hαm
      rcases a with _ | a
      · simp [LftVar.freeLifetimes, LftVar.toFree?] at hb
      · simp [LftVar.freeLifetimes, LftVar.toFree?] at hb
        exact hα (hb ▸ ha)
  have hC : b ∉ LftVarConstraint.lifetimes
      (LftOptConstraint.closeBody γs (f_d.instConstraints αs)) := by
    rcases h with hb | ⟨hα, -⟩
    · exact LftVarConstraint.not_mem_lifetimes_closeLft hb _
    · refine LftVarConstraint.not_mem_lifetimes_closeLft_of ?_
      intro hm
      obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨c₁, -, rfl⟩ := List.mem_map.mp hc₀
      have hl : ∀ a, b ∈ LftVar.freeLifetimes (LftVar.ofOpt (f_d.binders.lftArg αs a)) →
          False := by
        intro a hb
        unfold TypeDecl.lftArg at hb
        cases hi : f_d.binders.lifetimes.findIdx? (fun x => x.name = a) with
        | none => simp [hi, LftVar.freeLifetimes, LftVar.toFree?] at hb
        | some i =>
            simp only [hi] at hb
            cases hαi : αs[i]? with
            | none => simp [hαi, LftVar.freeLifetimes, LftVar.toFree?] at hb
            | some o =>
                simp only [hαi, Option.getD_some] at hb
                rcases o with _ | o
                · simp [LftVar.freeLifetimes, LftVar.toFree?] at hb
                · simp [LftVar.freeLifetimes, LftVar.toFree?] at hb
                  exact hα (hb ▸ List.mem_of_getElem? hαi)
      rcases hm with hm | hm
      · exact hl _ hm
      · exact hl _ hm
  simp only [FunDecl.sig, Value.allLifetimes, Finset.mem_union, not_or]
  refine ⟨⟨hC, fun hm => ?_⟩, hval _⟩
  obtain ⟨v, hv, hbv⟩ := (Values.mem_foldl_allLifetimes_iff.mp hm).resolve_left
    (Finset.notMem_empty b)
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hv
  exact hval _ hbv

/-- **Fresh-choice independence of the instantiated signature.** Exchanging the
    lifetimes `γ⃗` bound by a signature for other lifetimes `γ⃗'` fresh for its
    arguments, the lifetime arguments being renamed accordingly, does not change
    the signature. -/
theorem FunDecl.sig_rename_fresh (f_d : FunDecl) {γs γs' : List Lifetime}
    {αs : List (Option Lifetime)} {τs : List Value} (ρ : Equiv.Perm Lifetime)
    (hγ : γs.map ρ = γs')
    (hfix : ∀ x, x ∉ γs → x ∉ γs' → ρ x = x)
    (hα : ∀ x ∈ γs', some x ∉ αs)
    (hτ : ∀ x ∈ γs', ∀ v ∈ τs, x ∉ v.allLifetimes)
    (hτγ : ∀ x ∈ γs, ∀ v ∈ τs, x ∉ v.allLifetimes) :
    f_d.sig γs' (αs.map (Option.map ρ)) τs = f_d.sig γs αs τs := by
  have hτs : τs.map (Value.substLifetimes ρ) = τs :=
    (List.map_congr_left (fun v hv => Value.substLifetimes_eq_self (fun x hx =>
      hfix x (fun h => hτγ x h v hv hx) (fun h => hτ x h v hv hx)))).trans (List.map_id _)
  calc f_d.sig γs' (αs.map (Option.map ρ)) τs
      = f_d.sig (γs.map ρ) (αs.map (Option.map ρ)) (τs.map (Value.substLifetimes ρ)) := by
        rw [hγ, hτs]
    _ = (f_d.sig γs αs τs).substLifetimes ρ := (FunDecl.sig_substLifetimes ρ.injective _ _ _ _).symm
    _ = f_d.sig γs αs τs := Value.substLifetimes_eq_self (fun x hx => hfix x ?_ ?_)
  · exact fun h => FunDecl.not_mem_allLifetimes_sig f_d γs αs τs (Or.inl h) hx
  · exact fun h => FunDecl.not_mem_allLifetimes_sig f_d γs αs τs (Or.inr ⟨hα x h,
      fun v hv => hτ x h v hv⟩) hx

/-! ### Callability across context weakening -/

/-- Callability (with `∅` counted as live) is monotone in the live lifetimes of the
    context; the opening lifetimes of function pointers are chosen afresh. -/
theorem Value.CallableAt.ctxMono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) {τ : Value}
    (h : τ.CallableAt D Δ (live := LftLiveOpt) Γ) :
    τ.CallableAt D Δ (live := LftLiveOpt) Γ' := by
  have hoptL : ∀ {Γ Γ' : LftCtx}, (∀ α, LftLive Γ α → LftLive Γ' α) →
      ∀ {α : Option Lifetime}, LftLiveOpt Γ α → LftLiveOpt Γ' α := by
    rintro Γ Γ' hmap (_ | a) h
    · trivial
    · exact hmap a h
  have hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) :=
    fun ρ _ _ h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  revert Γ Γ'
  refine Value.induct_open (motive := fun τ => ∀ {Γ Γ' : LftCtx},
      (∀ α, LftLive Γ α → LftLive Γ' α) → τ.CallableAt D Δ (live := LftLiveOpt) Γ →
        τ.CallableAt D Δ (live := LftLiveOpt) Γ')
    ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit => intro l Γ Γ' _ h; exact .lit rfl
  case var =>
    intro a Γ Γ' _ h
    cases h with
    | var he hv => exact .var he hv
    | _ => cases ‹_ = _›
  case tuple =>
    intro τs ih Γ Γ' hmap h
    cases h with
    | tuple he hc =>
        cases he
        exact .tuple rfl (fun i hi => ih _ (List.getElem_mem hi) hmap (hc i hi))
    | _ => cases ‹_ = _›
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' hmap h
    cases h with
    | mutBorrow he hα hp hc =>
        cases he
        exact .mutBorrow rfl (hoptL hmap hα) (ihp hmap hp) (ihc hmap hc)
    | _ => cases ‹_ = _›
  case shrBorrow =>
    intro α τ ih Γ Γ' hmap h
    cases h with
    | shrBorrow he hα hc =>
        cases he
        exact .shrBorrow rfl (hoptL hmap hα) (ih hmap hc)
    | _ => cases ‹_ = _›
  case mutLoan => intro α τ _ Γ Γ' _ h; cases h <;> cases ‹_ = _›
  case shrLoan => intro α τ _ Γ Γ' _ h; cases h <;> cases ‹_ = _›
  case resLoan => intro α τ_p τ_c β τ_f _ _ _ Γ Γ' _ h; cases h <;> cases ‹_ = _›
  case resBorrow => intro α τ_p β τ_f _ _ Γ Γ' _ h; cases h <;> cases ‹_ = _›
  case bot => intro τ _ Γ Γ' _ h; cases h <;> cases ‹_ = _›
  case symbolic => intro s l Γ Γ' _ h; cases h <;> cases ‹_ = _›
  case ifThenElse => intro s τ₀ τ₁ _ _ Γ Γ' _ h; cases h <;> cases ‹_ = _›
  case box =>
    intro τ ih Γ Γ' hmap h
    cases h with
    | box he hc => cases he; exact .box rfl (ih hmap hc)
    | _ => cases ‹_ = _›
  case adt =>
    intro T αs τs ih Γ Γ' hmap h
    cases h with
    | adt he hd hcl hαs hτs =>
        cases he
        exact .adt rfl hd hcl (fun i hi => hoptL hmap (hαs i hi))
          (fun j hj => ih _ (List.getElem_mem hj) hmap (hτs j hj))
    | _ => cases ‹_ = _›
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' hmap h
    cases h with
    | cons he hυs =>
        cases he
        exact .cons rfl (fun k hk => ihυ _ (List.getElem_mem hk) hmap (hυs k hk))
    | _ => cases ‹_ = _›
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' hmap h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ'.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) n
    obtain ⟨hτs, hτ⟩ := h.fnPtr_forall hl (hfr.mono Finset.subset_union_left)
    have hmap' : ∀ α, LftLive (Γ.addLives βs) α → LftLive (Γ'.addLives βs) α := by
      intro α hα
      rcases LftLive.addLives_iff.mp hα with hα | hα
      · exact LftLive.addLives_iff.mpr (Or.inl (hmap α hα))
      · exact LftLive.addLives_iff.mpr (Or.inr hα)
    exact .fnPtr rfl (hfr.mono Finset.subset_union_right)
      (fun k hk => (ihop 0 (βs.map some)).1 _ (List.getElem_mem hk) hmap'
        (hτs _ (List.getElem_mem hk)))
      ((ihop 0 (βs.map some)).2 hmap' hτ)

/-! ### Re-choosing the fresh lifetimes of an extended context -/

/-- Lifetimes fresh for a set, exchanged with lifetimes fresh for a larger set
    along a permutation fixing the smaller one. -/
theorem Fresh.exists_swap {n : Nat} {βs : List Lifetime} {X Y : Finset Lifetime}
    (hfr : Fresh n βs X) :
    ∃ (βs' : List Lifetime) (ρ : Equiv.Perm Lifetime), Fresh n βs' Y ∧ βs.map ρ = βs' ∧
      (∀ x ∈ X, ρ x = x) ∧ (∀ β ∈ βs', β ∉ X) ∧ (∀ x, x ∉ βs → x ∉ βs' → ρ x = x) := by
  obtain ⟨hlenβ, hndβ, hdisjβ⟩ := hfr
  have hβ : ∀ β ∈ βs, β ∉ X := by
    intro β hβ hX
    have : β ∈ βs.toFinset ∩ X := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hX⟩
    rw [hdisjβ] at this
    exact Finset.notMem_empty _ this
  obtain ⟨βs', hlen', hnd', hfr'⟩ := Lifetime.exists_fresh_list (Y ∪ X ∪ βs.toFinset) n
  have hdisj : ∀ β ∈ βs, β ∉ βs' := fun β hβ hβ' =>
    hfr' β hβ' (Finset.mem_union_right _ (List.mem_toFinset.mpr hβ))
  refine ⟨βs', Lifetime.swapList βs βs', ⟨hlen', hnd', ?_⟩,
    Lifetime.swapList_map hndβ hnd' hdisj (by omega),
    fun x hx => Lifetime.swapList_fix (fun h => hβ x h hx) (fun h => hfr' x h (by simp [hx])),
    fun β hβ hX => hfr' β hβ (by simp [hX]), fun x h₁ h₂ => Lifetime.swapList_fix h₁ h₂⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  exact fun hx hY => hfr' x hx (by simp [hY])

/-- **Forgettability in an extended context, across context weakening.** The
    lifetimes opened by the extension are chosen afresh for the weaker context. -/
theorem Forgettable.extend_ctxLe {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    (hle : Ctx.Le Γ Γ') {n : Nat} {C : List LftVarConstraint} {X : Finset Lifetime}
    {inside : Bool} {τ : Value} {βs : List Lifetime}
    (hτX : ∀ x ∈ τ.allLifetimes, x ∈ X) (hCX : ∀ x ∈ LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : Fresh n βs (Γ.lifetimes ∪ X))
    (h : Forgettable D Δ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) ∅ inside τ) :
    ∃ βs', Fresh n βs' (Γ'.lifetimes ∪ X) ∧
      Forgettable D Δ (Γ'.extend βs' (LftVarConstraint.openFree (βs'.map some) C)) ∅ inside τ := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, hβ', -⟩ :=
    Fresh.exists_swap (Y := Γ'.lifetimes ∪ X ∪ Γ.lifetimes) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
  have hfixX : ∀ x ∈ X, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hρ := Forgettable.substLifetimesR ρ h
  rw [LftCtx.extend_substLifetimesR, LftVarConstraint.substLifetimes_openFree, hmap,
    LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixX x (hCX x hx)),
    show LftCtx.substLifetimes ρ Γ = Γ from LftCtx.substLifetimes_eq_self ρ hfixΓ,
    Value.substLifetimes_eq_self (fun x hx => hfixX x (hτX x hx)), Finset.image_empty] at hρ
  have hβΓ : ∀ β ∈ βs', β ∉ Γ.live := by
    intro β hβ hl
    have hΓ : β ∈ Γ.lifetimes := by
      simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)
    exact hfr'.not_mem hβ (Finset.mem_union_right _ hΓ)
  exact ⟨βs', hfr'.mono (fun x hx => Finset.mem_union_left _ hx),
    hρ.mono (hle.extend hβΓ _)⟩

/-! ### Closing commutes with renamings sending the closed lifetimes to the new ones -/

/-- The position of an image lifetime, for a map injective on `βs` whose other images
    avoid the image of `βs`. -/
theorem List.idxOf?_map_of_out {f : Lifetime → Lifetime} :
    ∀ (βs : List Lifetime), (βs.map f).Nodup → ∀ a, (a ∉ βs → f a ∉ βs.map f) →
      (βs.map f).idxOf? (f a) = βs.idxOf? a
  | [], _, _, _ => rfl
  | b :: bs, hnd, a, hout => by
      have hnd' : (bs.map f).Nodup := (List.nodup_cons.mp hnd).2
      by_cases hab : b = a
      · subst hab
        simp only [List.map_cons, List.idxOf?_cons, beq_self_eq_true, if_true]
      · have hfab : f b ≠ f a := by
          intro he
          by_cases ha : a ∈ bs
          · exact (List.nodup_cons.mp hnd).1 (he ▸ List.mem_map_of_mem ha)
          · exact hout (fun h => (List.mem_cons.mp h).elim (fun h' => hab h'.symm) ha)
              (he ▸ List.mem_cons_self ..)
        have hout' : a ∉ bs → f a ∉ bs.map f := fun ha hm =>
          hout (fun h => (List.mem_cons.mp h).elim (fun h' => hab h'.symm) ha)
            (List.mem_cons_of_mem _ hm)
        simp only [List.map_cons, List.idxOf?_cons, beq_iff_eq, hab, hfab, if_false,
          List.idxOf?_map_of_out bs hnd' a hout']

theorem LftVar.closeLft_rename_of {σ : Lifetime → Lifetime} {βs : List Lifetime}
    (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a) (k : Nat) (a : LftVar) :
    (LftVar.closeLft k βs a).rename σ = LftVar.closeLft k (βs.map σ) (a.rename σ) := by
  cases a with
  | free α =>
      simp only [LftVar.closeLft, LftVar.rename, hidx]
      cases βs.idxOf? α with
      | none => rfl
      | some i => rfl
  | bound b => rfl

theorem LftVarConstraint.closeLft_substLifetimes_of {σ : Lifetime → Lifetime}
    {βs : List Lifetime} (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a) (k : Nat)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes σ (LftVarConstraint.closeLft k βs C) =
      LftVarConstraint.closeLft k (βs.map σ) (LftVarConstraint.substLifetimes σ C) := by
  simp only [LftVarConstraint.substLifetimes, LftVarConstraint.closeLft, List.map_map,
    Function.comp_def, Option.map_map]
  refine List.map_congr_left (fun c _ => ?_)
  simp only [LftVar.closeLft_rename_of hidx]

theorem Value.closeLft_substLifetimes_of {σ : Lifetime → Lifetime} {βs : List Lifetime}
    (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a) (τ : Value) :
    ∀ k, (τ.closeLft k βs).substLifetimes σ = (τ.substLifetimes σ).closeLft k (βs.map σ) := by
  have hopt : ∀ k (a : Option LftVar),
      (a.map (LftVar.closeLft k βs)).map (LftVar.rename σ) =
        (a.map (LftVar.rename σ)).map (LftVar.closeLft k (βs.map σ)) := by
    intro k a
    cases a with
    | none => rfl
    | some a => simp only [Option.map_some, LftVar.closeLft_rename_of hidx]
  have hlist : ∀ (τs : List Value),
      (∀ τ ∈ τs, ∀ k, (τ.closeLft k βs).substLifetimes σ =
        (τ.substLifetimes σ).closeLft k (βs.map σ)) →
      ∀ k, (τs.map (Value.closeLft k βs)).map (Value.substLifetimes σ) =
        (τs.map (Value.substLifetimes σ)).map (Value.closeLft k (βs.map σ)) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.closeLft, Value.substLifetimes]
  | tuple τs ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ihp, ihc]
  | shrBorrow α τ ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ih]
  | mutLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ih]
  | shrLoan α τ ih =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hopt, ihp, ihf]
  | box τ ih => intro k; simp only [Value.closeLft, Value.substLifetimes, ih]
  | bot τ ih => intro k; simp only [Value.closeLft, Value.substLifetimes, ih]
  | adt T αs τs ih =>
      intro k
      simp only [Value.closeLft, Value.substLifetimes, hlist τs ih k, List.map_map,
        Function.comp_def, hopt]
  | cons T n τs υs ihτ ihυ =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, hlist τs ihτ k, hlist υs ihυ k]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Value.closeLft, Value.substLifetimes_fnPtr, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.closeLft_substLifetimes_of hidx]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.substLifetimes, ih₀, ih₁]

theorem LftOptConstraint.closeBody_substLifetimes_of {σ : Lifetime → Lifetime}
    {βs : List Lifetime} (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a)
    (C : List LftOptConstraint) :
    LftVarConstraint.substLifetimes σ (LftOptConstraint.closeBody βs C) =
      LftOptConstraint.closeBody (βs.map σ) (LftOptConstraint.substLifetimes σ C) := by
  simp only [LftOptConstraint.closeBody, LftVarConstraint.closeBody]
  rw [LftVarConstraint.closeLft_substLifetimes_of hidx]
  congr 1
  simp only [LftVarConstraint.substLifetimes, LftOptConstraint.substLifetimes, List.map_map,
    Function.comp_def, LftOptConstraint.toVar, LftVar.map_rename_ofOpt]

/-- **The instantiated signature commutes with a renaming sending the bound lifetimes `γ⃗`
    injectively to `γ⃗.map σ`, and no other lifetime into them** (`FunDecl.sig_substLifetimes`
    without injectivity). -/
theorem FunDecl.sig_substLifetimes_of {σ : Lifetime → Lifetime} {γs : List Lifetime}
    (hidx : ∀ a, (γs.map σ).idxOf? (σ a) = γs.idxOf? a)
    (f_d : FunDecl) (αs : List (Option Lifetime)) (τs : List Value) :
    (f_d.sig γs αs τs).substLifetimes σ =
      f_d.sig (γs.map σ) (αs.map (Option.map σ)) (τs.map (Value.substLifetimes σ)) := by
  simp only [FunDecl.sig, Value.substLifetimes_fnPtr, List.length_map,
    LftOptConstraint.closeBody_substLifetimes_of hidx, FunDecl.instConstraints_substLifetimes,
    List.map_map, Function.comp_def, Value.closeBody, Value.closeLft_substLifetimes_of hidx,
    Value.substDecl_substLifetimes, ofOpt_rename]

end BorrowCheck.BC

end
