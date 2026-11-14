module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeaderNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower
public import BorrowCheck.BC.Proofs.ReplaceBot

/-!
# Headers across a LOWER (R27.12 §2; item 2 of the LOWER round)

A LOWER at depth (`Env.LowerStepAtDepthF`) rewrites the header `αs₁` of one unanchored folded value
`K₁` below a folded value `K` into `αs'₁`, keeping its fields. Positions keep a BC header
(`Env.BCHeaderAt.of_lowerWrite`), possibly a different one: a header read through `K₁`'s declared
field types changes with `αs₁`, but a mutable-borrow type reached through structural heads stays one
(`BC.Value.structAt_substDecl_mutBorrow`), since the substitution of lifetime arguments keeps the
shape. So a borrow header-less after the step was header-less before it
(`Env.LowerStepAtDepthF.headerless_back`). Existence only: the header itself may change.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

theorem Value.StructAt.nil_eq {τ u : Value} (h : Value.StructAt τ [] u) : τ = u := by
  cases h
  rfl

/-- **Changing the lifetime arguments keeps a mutable-borrow type at a structural path**; its
    region is the same, or the instantiation of the same declared region. -/
theorem Value.structAt_substDecl_mutBorrow {T_d : TypeDecl} {L L' : List (Option LftVar)}
    {τs : List Value} :
    ∀ (R : PathElems) (τ : Value) {β : Option LftVar} {P C : Value},
      Value.StructAt (τ.substDecl T_d L τs) R (.mutBorrow β P C) →
      ∃ β' P' C', Value.StructAt (τ.substDecl T_d L' τs) R (.mutBorrow β' P' C') ∧
        (β' = β ∨ ∃ α, β = T_d.substLftVar L α ∧ β' = T_d.substLftVar L' α) := by
  intro R
  induction R with
  | nil =>
      intro τ β P C h
      have he := h.nil_eq
      cases τ with
      | var a =>
          refine ⟨β, P, C, ?_, .inl rfl⟩
          simp only [Value.substDecl] at he ⊢
          rw [he]
          exact .nil
      | mutBorrow α τ_p τ_c =>
          simp only [Value.substDecl, Value.mutBorrow.injEq] at he
          exact ⟨_, _, _, by simp only [Value.substDecl]; exact .nil, .inr ⟨α, he.1.symm, rfl⟩⟩
      | _ => simp [Value.substDecl] at he
  | cons e R ih =>
      intro τ β P C h
      cases τ with
      | var a =>
          refine ⟨β, P, C, ?_, .inl rfl⟩
          simp only [Value.substDecl] at h ⊢
          exact h
      | box τ₀ =>
          simp only [Value.substDecl] at h ⊢
          cases h with
          | box h₀ =>
              obtain ⟨β', P', C', h', hβ⟩ := ih τ₀ h₀
              exact ⟨β', P', C', .box h', hβ⟩
      | mutBorrow α τ_p τ_c =>
          simp only [Value.substDecl] at h ⊢
          cases h with
          | mutBorrow h₀ =>
              obtain ⟨β', P', C', h', hβ⟩ := ih τ_c h₀
              exact ⟨β', P', C', .mutBorrow h', hβ⟩
      | tuple vs =>
          simp only [Value.substDecl] at h ⊢
          cases h with
          | tuple hi h₀ =>
              rw [List.getElem?_map] at hi
              obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hi
              obtain ⟨β', P', C', h', hβ⟩ := ih τ₀ h₀
              exact ⟨β', P', C', .tuple (by rw [List.getElem?_map, hτ₀]; rfl) h', hβ⟩
      | cons U n υs ws =>
          simp only [Value.substDecl] at h ⊢
          cases h with
          | cons hi h₀ =>
              rw [List.getElem?_map] at hi
              obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hi
              obtain ⟨β', P', C', h', hβ⟩ := ih τ₀ h₀
              exact ⟨β', P', C', .cons (by rw [List.getElem?_map, hτ₀]; rfl) h', hβ⟩
      | lit | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | adt | bot | fnPtr
      | symbolic | ifThenElse =>
          simp only [Value.substDecl] at h
          cases h

/-- Instantiating with optional free lifetimes, a free or empty region stays free or empty. -/
theorem TypeDecl.substLftVar_ofOpt_exists {T_d : TypeDecl} {L L' : List (Option Lifetime)}
    {α : Option LftVar} {β : Option Lifetime}
    (h : (β : Option LftVar) = T_d.substLftVar (L.map LftVar.ofOpt) α) :
    ∃ β' : Option Lifetime, T_d.substLftVar (L'.map LftVar.ofOpt) α = (β' : Option LftVar) := by
  match α with
  | none => exact ⟨none, rfl⟩
  | some (.bound b) =>
      cases β with
      | none => simp [TypeDecl.substLftVar] at h
      | some x => simp [TypeDecl.substLftVar] at h
  | some (.free a) =>
      simp only [TypeDecl.substLftVar, TypeDecl.lftArg]
      split
      · rename_i i _
        rw [List.getElem?_map]
        cases L'[i]? with
        | none => exact ⟨none, rfl⟩
        | some y =>
            refine ⟨y, ?_⟩
            cases y with
            | none => rfl
            | some z => rfl
      · exact ⟨none, rfl⟩

/-- **Changing the header keeps a mutable-borrow type at a structural path of a field type**, with
    a free or empty region. -/
theorem TypeDecl.fieldTypes_structAt_mutBorrow {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List Value} {γs : List (Option Lifetime)} {k : Nat}
    {τf : Value} {R : PathElems} {β : Option Lifetime} {P C : Value}
    (hk : (T_d.fieldTypes n αs τs γs)[k]? = some τf)
    (h : Value.StructAt τf R (.mutBorrow β P C)) :
    ∃ (τf' : Value) (β' : Option Lifetime) (P' C' : Value), (T_d.fieldTypes n αs' τs γs)[k]? = some τf' ∧
      Value.StructAt τf' R (.mutBorrow β' P' C') := by
  simp only [TypeDecl.fieldTypes, List.getElem?_map] at hk ⊢
  obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨β', P', C', h', hβ⟩ := Value.structAt_substDecl_mutBorrow R τ₀ h
  have hτ : (Option.map (fun τ => Value.substDecl (T_d.ctorBinders n)
      (List.map LftVar.ofOpt (List.mapIdx (fun i _ => αs'[i]?.getD none) T_d.lifetimes ++ γs))
      τs τ) (T_d.ctor n).types[k]?) = some (τ₀.substDecl (T_d.ctorBinders n)
      (List.map LftVar.ofOpt (List.mapIdx (fun i _ => αs'[i]?.getD none) T_d.lifetimes ++ γs))
      τs) := by rw [hτ₀]; rfl
  rcases hβ with rfl | ⟨α, hα, rfl⟩
  · exact ⟨_, β, P', C', hτ, h'⟩
  · obtain ⟨β'', hβ''⟩ := TypeDecl.substLftVar_ofOpt_exists hα
    exact ⟨_, β'', P', C', hτ, hβ'' ▸ h'⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem Value.upToFoldedChildAt_adt_header {T : String} {n : Nat} {cons : Bool}
    {h h' : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (e : PathElem) :
    (Value.adt T n cons h' τs vs ηs ζ φ).upToFoldedChildAt e =
      (Value.adt T n cons h τs vs ηs ζ φ).upToFoldedChildAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

theorem Value.visibleAlongUpToFolded_adt_header {T : String} {n : Nat} {cons : Bool}
    {h h' : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (R : PathElems) :
    (Value.adt T n cons h τs vs ηs ζ φ).VisibleAlongUpToFolded R ↔
      (Value.adt T n cons h' τs vs ηs ζ φ).VisibleAlongUpToFolded R := by
  cases R with
  | nil => simp [Value.visibleAlongUpToFolded_nil]
  | cons e R =>
      simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt_adt_header (h := h) e]

theorem Value.read_adt_header {T : String} {n : Nat} {cons : Bool}
    {h h' : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {x : Value} {e : PathElem}
    {R : PathElems} :
    Read (Value.adt T n cons h τs vs ηs ζ φ) (e :: R) x ↔
      Read (Value.adt T n cons h' τs vs ηs ζ φ) (e :: R) x := by
  simp only [Read.cons_iff, Value.childAt_adt_header (h := h) (h' := h') e]

/-- **A write of an unanchored folded value differing only in its header keeps the visible
    paths.** -/
theorem Write.visibleAlong_header {x x' : Value} {S : PathElems} {T : String} {n : Nat}
    {h h' : Option AdtHeader} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hw : Write x S (.adt T n false h' τs vs ηs ζ φ) x')
    (hr : Read x S (.adt T n false h τs vs ηs ζ φ)) (R : PathElems) (hv : x.VisibleAlong R) :
    x'.VisibleAlong R := by
  by_cases hR : ∃ e T, R = S ++ e :: T
  · obtain ⟨e, T, rfl⟩ := hR
    exact absurd (Value.visibleAlong_append_read hv hr) Value.not_visibleAlong_folded
  · exact (hw.visibleAlong_iff R (fun e T h => hR ⟨e, T, h⟩)).mpr hv

section LowerWrite

variable {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {e₀ : PathElem} {K : Value} {T₁ : String}
  {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Value} {τs₁ : List BC.Value}
  {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
  (hK : EnvRead Ω ⟨p, Q⟩ K) (hKb : K.HeaderBarrier)
  (hr : EnvRead Ω ⟨p, Q ++ e₀ :: P⟩ (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
  (hw : EnvWrite Ω ⟨p, Q ++ e₀ :: P⟩ (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) Ω')
include hK hKb hr hw

/-- **Visible paths are kept.** -/
theorem Env.visibleInBinding_lowerWrite {q : Path} (hq : Ω.VisibleInBinding q) : Ω'.VisibleInBinding q := by
  by_cases hext : ∃ (e : PathElem) (S : PathElems), q = (⟨p, Q ++ e₀ :: P⟩ : Path) ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hext
    have h := (EnvRead.visibleInBinding_append hr (e :: S)).mp hq
    exact absurd h.1 (Env.not_visibleInBinding_inFold hK hKb)
  · exact (hw.visibleInBinding_iff q fun e S h => hext ⟨e, S, h⟩).mpr hq

omit hK hKb in
/-- **Visible-up-to-folded paths are kept.** -/
theorem Env.visibleUpToFoldedInBinding_lowerWrite {q : Path} (hq : Ω.VisibleUpToFoldedInBinding q) :
    Ω'.VisibleUpToFoldedInBinding q := by
  by_cases hext : ∃ (e : PathElem) (S : PathElems), q = (⟨p, Q ++ e₀ :: P⟩ : Path) ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hext
    have h := (EnvRead.visibleUpToFoldedInBinding_append hr (e :: S)).mp hq
    exact (hw.visibleUpToFoldedInBinding_append (e :: S)).mpr
      ⟨h.1, (Value.visibleAlongUpToFolded_adt_header _).mp h.2⟩
  · exact (hw.visibleUpToFoldedInBinding_iff q fun e S h => hext ⟨e, S, h⟩).mpr hq

/-- **Reads at visible paths keep their BC view**, as for a NORM
    (`Env.read_visible_normWrite`). -/
theorem Env.read_visible_lowerWrite {q : Path} (hq : Ω.VisibleInBinding q) {v : Value}
    (hv : EnvRead Ω q v) : ∃ v', EnvRead Ω' q v' ∧ v'.toBC = v.toBC := by
  obtain ⟨qp, qP⟩ := q
  by_cases h1 : Path.IsPrefix ⟨p, Q ++ e₀ :: P⟩ ⟨qp, qP⟩
  · exfalso
    obtain ⟨hpos, t, ht⟩ := h1
    simp only at hpos ht
    subst hpos ht
    exact Env.not_visibleInBinding_inFold hK hKb (P₁ := P ++ t) (by simpa using hq)
  by_cases h2 : Path.IsPrefix ⟨qp, qP⟩ ⟨p, Q ++ e₀ :: P⟩
  · obtain ⟨hpos, t, ht⟩ := h2
    simp only at hpos ht
    subst hpos
    obtain ⟨a', hQ, hta⟩ : ∃ a', Q = qP ++ a' ∧ t = a' ++ e₀ :: P := by
      rcases List.append_eq_append_iff.mp ht with ⟨a', hQ, hta⟩ | ⟨c', hqP, hc'⟩
      · exact ⟨a', hQ, hta⟩
      · cases c' with
        | nil =>
            simp only [List.append_nil, List.nil_append] at hqP hc'
            exact ⟨[], by simp [hqP], by simp [hc']⟩
        | cons e c'' =>
            simp only [List.cons_append, List.cons.injEq] at hc'
            obtain ⟨rfl, -⟩ := hc'
            subst hqP
            exact absurd hq (Env.not_visibleInBinding_inFold hK hKb)
    · subst hQ hta
      have hw' : EnvWrite Ω ⟨qp, qP ++ (a' ++ e₀ :: P)⟩
          (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) Ω' := by simpa using hw
      obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw'
      cases EnvRead.det hr₁ hv
      have hr' : EnvRead Ω' ⟨qp, qP⟩ v₁' := by
        have h := (EnvWrite.read_append (π' := []) hw₀ (r := v₁')).mpr (.base rfl rfl)
        simpa using h
      refine ⟨v₁', hr', ?_⟩
      obtain ⟨K₀, K₀', hrK, hwK, hwo⟩ := Write.split hw₁
      have hK₀ : EnvRead Ω ⟨qp, qP ++ a'⟩ K₀ := EnvRead.append hv hrK
      cases EnvRead.det hK₀ hK
      obtain ⟨-, K₁', -, -, hwK₁⟩ := Write.split (π₀ := [e₀]) (π₁ := P) hwK
      have hKK : K₀'.toBC = K.toBC := Write.toBC_container hKb.1 hwK₁
      exact Write.toBC_congr hwo hrK hKK
  · exact ⟨v, (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hv, rfl⟩

omit hKb in
/-- **Folded values are kept**, with the same header except at the lowered value itself, whose
    header becomes `αs'₁`; a visible position in a field stays visible. -/
theorem Env.readFold_lowerWrite {πf : Path} {T' : String} {n' : Nat} {hdr : Option AdtHeader}
    {τs' : List BC.Value} {vs' : List Value} {ηs' : List Lifetime} {ζ' : Option Lifetime}
    {φ' : Bool} (hf : EnvRead Ω πf (.adt T' n' false hdr τs' vs' ηs' ζ' φ')) :
    ∃ hdr' vs'', EnvRead Ω' πf (.adt T' n' false hdr' τs' vs'' ηs' ζ' φ') ∧
      (hdr' = hdr ∨ (hdr = some (αs₁, θ₁) ∧ hdr' = some (αs'₁, θ₁))) ∧
      ∀ (j : Nat) (v : Value) (R : PathElems), vs'[j]? = some v → v.VisibleAlong R →
        ∃ v'', vs''[j]? = some v'' ∧ v''.VisibleAlong R := by
  obtain ⟨fp, fP⟩ := πf
  by_cases h1 : Path.IsPrefix ⟨p, Q ++ e₀ :: P⟩ ⟨fp, fP⟩
  · obtain ⟨hpos, t, ht⟩ := h1
    simp only at hpos ht
    subst hpos ht
    obtain ⟨x, hx, hxt⟩ := EnvRead.split hf
    cases EnvRead.det hx hr
    cases t with
    | nil =>
        cases Read.det hxt (.base rfl rfl)
        have h := (EnvWrite.read_append (π' := []) hw (r := .adt T₁ n₁ false (some (αs'₁, θ₁))
          τs₁ vs₁ ηs₁ none φ₁)).mpr (.base rfl rfl)
        exact ⟨_, vs₁, by simpa using h, .inr ⟨rfl, rfl⟩, fun j v R hj hvR => ⟨v, hj, hvR⟩⟩
    | cons e t' =>
        exact ⟨hdr, vs', (EnvWrite.read_append hw).mpr (Value.read_adt_header.mp hxt), .inl rfl,
          fun j v R hj hvR => ⟨v, hj, hvR⟩⟩
  by_cases h2 : Path.IsPrefix ⟨fp, fP⟩ ⟨p, Q ++ e₀ :: P⟩
  · obtain ⟨hpos, t, ht⟩ := h2
    simp only at hpos ht
    subst hpos
    have hw' : EnvWrite Ω ⟨fp, fP ++ t⟩
        (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) Ω' := by
      rw [ht]; exact hw
    have hr' : EnvRead Ω ⟨fp, fP ++ t⟩ (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) := by
      rw [ht]; exact hr
    obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw'
    cases EnvRead.det hr₁ hf
    obtain ⟨x, hx, hxt⟩ := EnvRead.split hr'
    cases EnvRead.det hx hf
    have hread' : EnvRead Ω' ⟨fp, fP⟩ v₁' := by
      have h := (EnvWrite.read_append (π' := []) hw₀ (r := v₁')).mpr (.base rfl rfl)
      simpa using h
    cases hw₁ with
    | base hP hout =>
        subst hP hout
        exfalso
        exact h1 ⟨rfl, by rw [← ht]; simp⟩
    | fieldAdt hv hget hP hout hin =>
        cases hv
        subst hP hout
        rename_i υ_j υ' j t'
        refine ⟨hdr, vs'.set j υ', hread', .inl rfl, fun j' v R hj' hvR => ?_⟩
        by_cases hjj : j' = j
        · subst hjj
          rw [hget] at hj'
          cases hj'
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hxt
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ⟨υ', List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1,
            Write.visibleAlong_header hin hrc R hvR⟩
        · exact ⟨v, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact hj', hvR⟩
    | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | ifThenElse => simp_all
  · exact ⟨hdr, vs', (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hf, .inl rfl,
      fun j v R hj hvR => ⟨v, hj, hvR⟩⟩

/-- **A LOWER below a folded value keeps the existence of a BC header** (item 2): a visible header
    is kept; a header read in the fields of the lowered value is replaced by the mutable-borrow type
    at the same structural path of the lowered field type. -/
theorem Env.BCHeaderAt.of_lowerWrite {D : BC.DeclCtx} {π : Path} {β : Option Lifetime}
    {P' C : BC.Value} (h : Ω.BCHeaderAt D π β P' C) :
    ∃ β' P'' C', Ω'.BCHeaderAt D π β' P'' C' := by
  cases h with
  | visible hvis hrd hbc =>
      obtain ⟨v', hrd', he⟩ := Env.read_visible_lowerWrite hK hKb hr hw hvis hrd
      exact ⟨β, P', C, .visible (Env.visibleInBinding_lowerWrite hK hKb hr hw hvis) hrd' (he.trans hbc)⟩
  | folded hpos hprojs hvf hfold hkv hvisR hd hτf hst =>
      obtain ⟨hdr', vs'', hfold', hhdr, hvs⟩ := Env.readFold_lowerWrite hK hr hw hfold
      obtain ⟨v'', hkv'', hvis''⟩ := hvs _ _ _ hkv hvisR
      have hvf' := Env.visibleUpToFoldedInBinding_lowerWrite hr hw hvf
      rcases hhdr with rfl | ⟨hh, rfl⟩
      · exact ⟨β, P', C, .folded hpos hprojs hvf' hfold' hkv'' hvis'' hd hτf hst⟩
      · cases hh
        obtain ⟨τf', β', P'', C', hτf', hst'⟩ :=
          BC.TypeDecl.fieldTypes_structAt_mutBorrow (αs' := αs'₁) hτf hst
        exact ⟨β', P'', C', .folded hpos hprojs hvf' hfold' hkv'' hvis'' hd hτf' hst'⟩

/-- **Header-lessness pulls back across a LOWER below a folded value** (item 2). -/
theorem Env.BCHeaderless.of_lowerWrite {D : BC.DeclCtx} {π : Path} (h : Ω'.BCHeaderless D π) :
    Ω.BCHeaderless D π :=
  fun β P' C hh => by
    obtain ⟨β', P'', C', hh'⟩ := Env.BCHeaderAt.of_lowerWrite hK hKb hr hw hh
    exact h β' P'' C' hh'

end LowerWrite

/-- **Header-lessness pulls back across a LOWER at depth** (item 2). -/
theorem Env.LowerStepAtDepthF.headerless_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') {π : Path}
    (hπ : Ω'.BCHeaderless D π) : Ω.BCHeaderless D π := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP
  have hrM : EnvRead Ω ⟨i, Q ++ .field k :: P⟩
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩))
  have hwM : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) (Ω.update i out) :=
    .base hl (Write.append hrK hwK₁ hwK) rfl
  exact Env.BCHeaderless.of_lowerWrite (.base hl hrK) Value.HeaderBarrier.folded hrM hwM hπ

end BorrowCheck.LLBCA

end
