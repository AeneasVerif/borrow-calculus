/-
  BorrowCheck.BC.Proofs.PathMode — Properties of the mode reached along a path

  `path_mode` (`BC.PathModeTy`, `BC.PathMode`) is a function of its inputs; it does not
  depend on the symbols of the environment, and it depends on the lifetime context only
  through the ordering of the lifetimes met along the path.
-/
module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.ExtEquivTypes

@[expose] public section

namespace BorrowCheck.BC

/-- The mode reached along a path is unique. -/
theorem PathModeTy.det {Γ : LftCtx} {m m₁ m₂ : ExtSubtypeMode} {τ : Value} {P : PathElems}
    (h₁ : PathModeTy Γ m τ P m₁) (h₂ : PathModeTy Γ m τ P m₂) : m₁ = m₂ := by
  induction h₁ with
  | empty hP hm =>
      subst hP hm
      cases h₂ with
      | empty _ hm' => exact hm'.symm
      | box _ hP' => cases hP'
      | mutBorrow _ hP' => cases hP'
      | shrBorrow _ hP' => cases hP'
      | shrLoan _ hP' => cases hP'
      | mutLoan _ hP' => cases hP'
      | resLoan _ hP' => cases hP'
      | fieldTuple _ _ hP' => cases hP'
      | fieldCons _ _ hP' => cases hP'
  | box hv hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | box hv' hP' h' =>
          cases hv'
          cases hP'
          exact ih h'
      | mutBorrow hv' => cases hv'
      | shrBorrow hv' => cases hv'
      | shrLoan hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | mutBorrow hv hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | mutBorrow hv' hP' h' =>
          injection hv' with hα hp hc
          cases hP'
          subst hc
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
          subst hα
          exact ih h'
      | box hv' => cases hv'
      | shrBorrow hv' => cases hv'
      | shrLoan hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | shrBorrow hv hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | shrBorrow hv' hP' h' =>
          injection hv' with hα hc
          cases hP'
          subst hc
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
          subst hα
          exact ih h'
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | shrLoan hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | shrLoan hv hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | shrLoan hv' hP' h' =>
          injection hv' with hα hc
          cases hP'
          subst hc
          exact ih h'
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | shrBorrow hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | mutLoan hv hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | mutLoan hv' hP' h' =>
          injection hv' with hα hc
          cases hP'
          subst hc
          exact ih h'
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | shrBorrow hv' => cases hv'
      | shrLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | resLoan hv hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | resLoan hv' hP' h' =>
          injection hv' with hα hp hc hβ hf
          cases hP'
          subst hc
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
          subst hα
          exact ih h'
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | shrBorrow hv' => cases hv'
      | shrLoan hv' => cases hv'
      | mutLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | fieldTuple hv hi hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | fieldTuple hv' hi' hP' h' =>
          injection hv' with hτs
          injection hP' with he hP'
          injection he with hf
          subst hτs hf hP'
          rw [hi] at hi'
          cases hi'
          exact ih h'
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | shrBorrow hv' => cases hv'
      | shrLoan hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldCons hv' => cases hv'
  | fieldCons hv hi hP _ ih =>
      subst hv hP
      cases h₂ with
      | empty hP' => cases hP'
      | fieldCons hv' hi' hP' h' =>
          injection hv' with hT hn hτs hυs
          injection hP' with he hP'
          injection he with hf
          subst hυs hf hP'
          rw [hi] at hi'
          cases hi'
          exact ih h'
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | shrBorrow hv' => cases hv'
      | shrLoan hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'

/-- The mode reached along a path of an environment is unique. -/
theorem PathMode.det {Γ : LftCtx} {Ω : Env} {π : Path} {m₁ m₂ : ExtSubtypeMode}
    (h₁ : PathMode Γ Ω π m₁) (h₂ : PathMode Γ Ω π m₂) : m₁ = m₂ := by
  obtain ⟨hl₁, hp₁⟩ := h₁
  obtain ⟨hl₂, hp₂⟩ := h₂
  rw [hl₁] at hl₂
  cases hl₂
  exact hp₁.det hp₂

/-- The mode reached along a path does not depend on the symbols. -/
theorem PathModeTy.substSymbols (σ : SymbolId → SymbolId) {Γ : LftCtx}
    {m m' : ExtSubtypeMode} {τ : Value} {P : PathElems}
    (h : PathModeTy Γ m τ P m') : PathModeTy Γ m (τ.substSymbols σ) P m' := by
  induction h with
  | empty hP hm => exact .empty hP hm
  | box hv hP _ ih =>
      subst hv
      exact .box (by rw [Value.substSymbols]) hP ih
  | mutBorrow hv hP _ ih =>
      subst hv
      exact .mutBorrow (by rw [Value.substSymbols]) hP ih
  | shrBorrow hv hP _ ih =>
      subst hv
      exact .shrBorrow (by rw [Value.substSymbols]) hP ih
  | shrLoan hv hP _ ih =>
      subst hv
      exact .shrLoan (by rw [Value.substSymbols]) hP ih
  | mutLoan hv hP _ ih =>
      subst hv
      exact .mutLoan (by rw [Value.substSymbols]) hP ih
  | resLoan hv hP _ ih =>
      subst hv
      exact .resLoan (by rw [Value.substSymbols]) hP ih
  | fieldTuple hv hi hP _ ih =>
      subst hv
      exact .fieldTuple (by rw [Value.substSymbols]) (by rw [List.getElem?_map, hi]; rfl) hP ih
  | fieldCons hv hi hP _ ih =>
      subst hv
      exact .fieldCons (by rw [Value.substSymbols]) (by rw [List.getElem?_map, hi]; rfl) hP ih

/-- The mode reached along a path of an environment does not depend on the symbols. -/
theorem PathMode.substSymbols (σ : SymbolId → SymbolId) {Γ : LftCtx} {Ω : Env} {π : Path}
    {m : ExtSubtypeMode} (h : PathMode Γ Ω π m) : PathMode Γ (Ω.substSymbols σ) π m := by
  obtain ⟨hl, hp⟩ := h
  refine ⟨?_, hp.substSymbols σ⟩
  simp only [Env.lookup, Env.substSymbols, List.getElem?_map] at hl ⊢
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
  rw [hb]
  rfl

/-- `cross` agrees in two lifetime contexts ordering alike the lifetimes involved. -/
private theorem ExtSubtypeMode.cross_congr {Γ Γ' : LftCtx} {N : Lifetime → Prop}
    (hle : ∀ a b : Option Lifetime, (∀ x, a = some x → N x) → (∀ x, b = some x → N x) →
      (LftLe Γ a b ↔ LftLe Γ' a b))
    {m : ExtSubtypeMode} {β : Option Lifetime}
    (hm : ∀ ρ, m = .sharedExists ρ → ∀ x, ρ = some x → N x)
    (hβ : ∀ x, β = some x → N x) :
    ExtSubtypeMode.cross Γ m β = ExtSubtypeMode.cross Γ' m β ∧
      ∀ ρ, ExtSubtypeMode.cross Γ m β = .sharedExists ρ → ∀ x, ρ = some x → N x := by
  cases m with
  | regular => exact ⟨rfl, fun ρ h => by cases h⟩
  | fnptr => exact ⟨rfl, fun ρ h => by cases h⟩
  | sharedStrict => exact ⟨rfl, fun ρ h => by cases h⟩
  | sharedExists ρ =>
      have hρ := hm ρ rfl
      refine ⟨?_, ?_⟩
      · have h₁ := hle ρ β hρ hβ
        have h₂ := hle β ρ hβ hρ
        simp only [ExtSubtypeMode.cross]
        by_cases hl₁ : LftLe Γ ρ β
        · rw [if_pos hl₁, if_pos (h₁.mp hl₁)]
        · rw [if_neg hl₁, if_neg (fun h => hl₁ (h₁.mpr h))]
          by_cases hl₂ : LftLe Γ β ρ
          · rw [if_pos hl₂, if_pos (h₂.mp hl₂)]
          · rw [if_neg hl₂, if_neg (fun h => hl₂ (h₂.mpr h))]
      · intro ρ' h
        simp only [ExtSubtypeMode.cross] at h
        split_ifs at h with h₁ h₂
        · cases h
          exact hρ
        · cases h
          exact hβ

/-- The mode reached along a path is the same in two lifetime contexts ordering alike the
    lifetimes satisfying `N`, when the lifetimes of the type and of the initial mode
    satisfy `N`. -/
theorem PathModeTy.congr_ctx {Γ Γ' : LftCtx} {N : Lifetime → Prop}
    (hle : ∀ a b : Option Lifetime, (∀ x, a = some x → N x) → (∀ x, b = some x → N x) →
      (LftLe Γ a b ↔ LftLe Γ' a b))
    {m m' : ExtSubtypeMode} {τ : Value} {P : PathElems}
    (h : PathModeTy Γ m τ P m')
    (hm : ∀ ρ, m = .sharedExists ρ → ∀ x, ρ = some x → N x)
    (hτ : ∀ x ∈ τ.lifetimes, N x) : PathModeTy Γ' m τ P m' := by
  induction h with
  | empty hP hm' => exact .empty hP hm'
  | box hv hP _ ih =>
      subst hv
      exact .box rfl hP (ih hm (fun x hx => hτ x (by simp only [Value.lifetimes]; exact hx)))
  | @mutBorrow _ _ _ α _ _ _ _ hv hP _ ih =>
      subst hv
      have hα : ∀ x, α = some x → N x := fun x hx =>
        hτ x (by simp only [Value.lifetimes]; simp [hx])
      obtain ⟨heq, hm'⟩ := ExtSubtypeMode.cross_congr hle hm hα
      refine .mutBorrow rfl hP ?_
      rw [← heq]
      exact ih hm' (fun x hx => hτ x (by simp only [Value.lifetimes]; simp [hx]))
  | @shrBorrow m _ _ α _ _ _ hv hP _ ih =>
      subst hv
      have hα : ∀ x, α = some x → N x := fun x hx =>
        hτ x (by simp only [Value.lifetimes]; simp [hx])
      refine .shrBorrow rfl hP (ih ?_ (fun x hx => hτ x (by simp only [Value.lifetimes]; simp [hx])))
      intro ρ hρ
      unfold ExtSubtypeMode.share at hρ
      split_ifs at hρ
      cases hρ
      exact hα
  | shrLoan hv hP _ ih =>
      subst hv
      exact .shrLoan rfl hP (ih hm (fun x hx => hτ x (by simp only [Value.lifetimes]; simp [hx])))
  | @mutLoan m _ _ _ _ _ _ hv hP _ ih =>
      subst hv
      refine .mutLoan rfl hP (ih ?_ (fun x hx => hτ x (by simp only [Value.lifetimes]; simp [hx])))
      intro ρ hρ
      cases m with
      | regular => cases hρ
      | fnptr => cases hρ
      | sharedStrict => cases hρ
      | sharedExists _ => cases hρ
  | @resLoan _ _ _ α _ _ _ _ _ _ hv hP _ ih =>
      subst hv
      have hα : ∀ x, α = some x → N x := fun x hx =>
        hτ x (by simp only [Value.lifetimes]; simp [hx])
      obtain ⟨heq, hm'⟩ := ExtSubtypeMode.cross_congr hle hm hα
      refine .resLoan rfl hP ?_
      rw [← heq]
      exact ih hm' (fun x hx => hτ x (by simp only [Value.lifetimes]; simp [hx]))
  | fieldTuple hv hi hP _ ih =>
      subst hv
      exact .fieldTuple rfl hi hP (ih hm (fun x hx => hτ x (by
        simp only [Value.lifetimes]
        exact Values.lifetimes_subset_foldl (List.mem_of_getElem? hi) hx)))
  | fieldCons hv hi hP _ ih =>
      subst hv
      exact .fieldCons rfl hi hP (ih hm (fun x hx => hτ x (by
        simp only [Value.lifetimes]
        exact Values.lifetimes_subset_foldl (List.mem_of_getElem? hi) hx)))

/-- The mode reached along a path of an environment is the same in two lifetime contexts
    ordering alike the lifetimes satisfying `N`, when the lifetimes of the environment
    satisfy `N`. -/
theorem PathMode.congr_ctx {Γ Γ' : LftCtx} {N : Lifetime → Prop}
    (hle : ∀ a b : Option Lifetime, (∀ x, a = some x → N x) → (∀ x, b = some x → N x) →
      (LftLe Γ a b ↔ LftLe Γ' a b))
    {Ω : Env} {π : Path} {m : ExtSubtypeMode}
    (hΩ : ∀ p ∈ Ω.bindings, ∀ x ∈ p.2.lifetimes, N x)
    (h : PathMode Γ Ω π m) : PathMode Γ' Ω π m := by
  obtain ⟨hl, hp⟩ := h
  refine ⟨hl, hp.congr_ctx hle (fun ρ h => by cases h) ?_⟩
  simp only [Env.lookup] at hl
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact hΩ b (List.mem_of_getElem? hb)

/-- Proof-side: what Eval-Match-Adt (its premise `exists_shared_covariant` and
    `InstExists`) gives about the `c`-th constructor, instantiated with `γs`, at a path
    reached in the mode `m`: in a shared mode, its existential lifetimes are
    shared-covariant and instantiated with the mode lifetime (there are none in
    `shared-strict`). -/
def TypeDecl.MatchInstMode (D : DeclCtx) (T_d : TypeDecl) (c : Nat)
    (γs : List (Option Lifetime)) (m : ExtSubtypeMode) : Prop :=
  m.IsShared →
    T_d.ExistsSharedCovariant D c ∧
    (∀ ρ, m = .sharedExists ρ → γs = T_d.existsArgs c ρ) ∧
    (m = .sharedStrict → T_d.ctorExists c = [])

/-- The premises of Eval-Match-Adt for the `c`-th constructor give `MatchInstMode` at
    the mode of the matched path. -/
theorem TypeDecl.MatchInstMode.of_instExists {D : DeclCtx} {T_d : TypeDecl} {c : Nat}
    {Γ Γ' : LftCtx} {Ω : Env} {π : Path} {γs : List (Option Lifetime)} {m : ExtSubtypeMode}
    (hsv : ∀ m, PathMode Γ Ω π m → m.IsShared → T_d.ExistsSharedCovariant D c)
    (hinst : InstExists Γ Ω π (T_d.ctorExists c).length γs Γ')
    (hm : PathMode Γ Ω π m) : T_d.MatchInstMode D c γs m := by
  intro hsh
  refine ⟨hsv m hm hsh, ?_⟩
  cases hinst with
  | reveal hpm =>
      cases hm.det hpm
      rcases hsh with h | ⟨ρ, h⟩
      · cases h
      · cases h
  | view hpm hlen hρ =>
      cases hm.det hpm
      refine ⟨fun ρ' h => ?_, fun h => by cases h⟩
      cases h
      rw [TypeDecl.existsArgs, List.eq_replicate_iff]
      refine ⟨hlen, fun b hb => ?_⟩
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hb
      exact hρ l hl
  | none hn hγs =>
      refine ⟨fun ρ _ => ?_, fun _ => List.length_eq_zero_iff.mp hn⟩
      rw [hγs, TypeDecl.existsArgs, hn, List.replicate_zero]

end BorrowCheck.BC

end
