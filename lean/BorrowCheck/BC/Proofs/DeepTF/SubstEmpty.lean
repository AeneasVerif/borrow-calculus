/-
  BorrowCheck.BC.Proofs.DeepTF.SubstEmpty — `∅ ↦ γ` on declared signatures,
  callable well-formed endpoints (`CallWF`), and Lemma (R): between callable
  endpoints, deep trans-free shared subtyping is deep trans-free regular subtyping.

  The polarity lemma for `∅ ↦ γ` on `SubtypeDTF`/`SharedDTF` derivations that this
  file used to state was false after the higher-ranked function-pointer change
  (`∅ ↦ γ` rewrites `∅` inside function-pointer constraints, e.g.
  `fn<1>{∅ ≤ ⟨0,0⟩}() → ()` is not a subtype of its image `fn<1>{γ ≤ ⟨0,0⟩}() → ()`)
  and had no users; it was removed together with its private helpers.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Completeness
public import BorrowCheck.BC.Proofs.Callable

@[expose] public section

namespace BorrowCheck.BC

/-- `∅ ↦ γ` on optional lifetimes. -/
abbrev substEmptyOpt (γ : Lifetime) : Option LftVar → Option LftVar :=
  LftVar.mapFree (fun α => some (Lifetime.substEmpty γ α))

private theorem Value.substEmpty_eq (γ : Lifetime) (τ : Value) :
    τ.substEmpty γ = τ.mapOptLifetimes (fun α => some (Lifetime.substEmpty γ α)) := rfl

/-- At a bound lifetime, instantiation commutes with `∅ ↦ γ`. -/
private theorem TypeDecl.lftArg_substEmpty {T_d : TypeDecl} {αs : List (Option LftVar)}
    {γ x : Lifetime} (hlen : αs.length = T_d.lifetimes.length)
    (hx : x ∈ T_d.boundLifetimes) :
    substEmptyOpt γ (T_d.lftArg αs x) = T_d.lftArg (αs.map (substEmptyOpt γ)) x := by
  have hx' : ∃ b ∈ T_d.lifetimes, b.name = x := by
    simpa [TypeDecl.boundLifetimes] using hx
  obtain ⟨b, hb, hbx⟩ := hx'
  cases hfind : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none =>
      exact absurd (List.findIdx?_eq_none_iff.mp hfind b hb) (by simp [hbx])
  | some i =>
      have hi : i < αs.length := by
        rw [hlen]
        exact (List.findIdx?_eq_some_iff_getElem.mp hfind).1
      simp only [TypeDecl.lftArg, hfind, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]

/-- Instantiation of a type argument commutes with `∅ ↦ γ`. -/
private theorem TypeDecl.tyArg_substEmpty {T_d : TypeDecl} {τs : List Value} {γ : Lifetime}
    (a : String) :
    ((T_d.tyArg τs a).getD (.var a)).substEmpty γ =
      (T_d.tyArg (τs.map (Value.substEmpty γ)) a).getD (.var a) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [Value.substEmpty, Value.mapOptLifetimes]
  | some j =>
      simp only [List.getElem?_map]
      cases τs[j]? with
      | none => simp [Value.substEmpty, Value.mapOptLifetimes]
      | some t => simp

/-- Instantiating a declared type commutes with `∅ ↦ γ`, when the declared type
    has no `∅` and only bound lifetimes. -/
private theorem Value.substDecl_substEmpty_aux {T_d : TypeDecl} {γ : Lifetime} :
    ∀ τ : Value, τ.noEmptyLifetime → τ.allLifetimes ⊆ T_d.boundLifetimes →
      ∀ {αs : List (Option LftVar)} {τs : List Value}, αs.length = T_d.lifetimes.length →
      (τ.substDecl T_d αs τs).substEmpty γ =
        τ.substDecl T_d (αs.map (substEmptyOpt γ)) (τs.map (Value.substEmpty γ)) := by
  have hopt : ∀ {αs : List (Option LftVar)}, αs.length = T_d.lifetimes.length →
      ∀ (a : Option LftVar), a ≠ none → LftVar.freeLifetimes a ⊆ T_d.boundLifetimes →
      LftVar.mapFree (fun α => some (Lifetime.substEmpty γ α)) (T_d.substLftVar αs a) =
        T_d.substLftVar (αs.map (substEmptyOpt γ)) a := by
    intro αs hlen a ha hb
    rcases a with _ | (x | b)
    · exact absurd rfl ha
    · exact TypeDecl.lftArg_substEmpty hlen
        (hb (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
    · rfl
  have hsub : ∀ {s t : Finset Lifetime}, s ∪ t ⊆ T_d.boundLifetimes →
      s ⊆ T_d.boundLifetimes ∧ t ⊆ T_d.boundLifetimes := fun h =>
    ⟨fun x hx => h (Finset.mem_union_left _ hx), fun x hx => h (Finset.mem_union_right _ hx)⟩
  have hlist : ∀ {ts : List Value} {t : Value}, t ∈ ts →
      ts.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ⊆ T_d.boundLifetimes →
      t.allLifetimes ⊆ T_d.boundLifetimes := fun hm h x hx =>
    h (Values.mem_foldl_allLifetimes hm hx)
  intro τ
  induction τ using Value.induct with
  | lit | symbolic => intros; simp [Value.substEmpty, Value.mapOptLifetimes, Value.substDecl]
  | var a => intros; simp only [Value.substDecl]; exact TypeDecl.tyArg_substEmpty a
  | tuple ts ih =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left (fun t ht => by
        simpa only [Function.comp_apply, Value.substEmpty_eq] using
          ih t ht (hn t ht) (hlist ht hb) hlen)
  | mutBorrow α p c ihp ihc =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbc⟩ := hsub hb
      obtain ⟨hbα, hbp⟩ := hsub hb₁
      have hp := ihp hn.2.1 hbp (τs := τs) hlen
      have hc := ihc hn.2.2 hbc (τs := τs) hlen
      simp only [Value.substEmpty_eq] at hp hc
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, hp, hc,
        hopt hlen α hn.1 hbα]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbα, hbt⟩ := hsub hb
      have ht := ih hn.2 hbt (τs := τs) hlen
      simp only [Value.substEmpty_eq] at ht
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, ht,
        hopt hlen α hn.1 hbα]
  | resBorrow α p β f ihp ihf =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hbα, hbp⟩ := hsub hb₂
      have hp := ihp hn.2.2.1 hbp (τs := τs) hlen
      have hf := ihf hn.2.2.2 hbf (τs := τs) hlen
      simp only [Value.substEmpty_eq] at hp hf
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, hp, hf,
        hopt hlen α hn.1 hbα, hopt hlen β hn.2.1 hbβ]
  | resLoan α p c β f ihp ihc ihf =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hb₃, hbc⟩ := hsub hb₂
      obtain ⟨hbα, hbp⟩ := hsub hb₃
      have hp := ihp hn.2.2.1 hbp (τs := τs) hlen
      have hc := ihc hn.2.2.2.1 hbc (τs := τs) hlen
      have hf := ihf hn.2.2.2.2 hbf (τs := τs) hlen
      simp only [Value.substEmpty_eq] at hp hc hf
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, hp, hc, hf,
        hopt hlen α hn.1 hbα, hopt hlen β hn.2.1 hbβ]
  | box t ih | bot t ih =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      have ht := ih hn hb (τs := τs) hlen
      simp only [Value.substEmpty_eq] at ht
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, ht]
  | adt U βs ts ih =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbβ, hbt⟩ := hsub hb
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      · refine List.map_congr_left (fun β hβ => ?_)
        refine hopt hlen β (hn.1 β hβ) (fun x hx => hbβ ?_)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hx⟩
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply, Value.substEmpty_eq] using
            ih t ht (hn.2 t ht) (hlist ht hbt) hlen)
  | cons U n ts us iht ihu =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbt, hbu⟩ := hsub hb
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply, Value.substEmpty_eq] using
            iht t ht (hn.1 t ht) (hlist ht hbt) hlen)
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply, Value.substEmpty_eq] using
            ihu t ht (hn.2 t ht) (hlist ht hbu) hlen)
  | fnPtr n C ts t ihs ih =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbt⟩ := hsub hb
      obtain ⟨hbC, hbs⟩ := hsub hb₁
      have hlen' : (αs.map (·.map (LftVar.shift 0))).length = T_d.lifetimes.length := by
        simpa using hlen
      have hα' : (αs.map (substEmptyOpt γ)).map (·.map (LftVar.shift 0)) =
          (αs.map (·.map (LftVar.shift 0))).map (substEmptyOpt γ) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun a _ => (LftVar.mapFree_map_shift _ 0 a).symm)
      have hτ' : (τs.map (Value.substEmpty γ)).map (Value.shiftLft 0) =
          (τs.map (Value.shiftLft 0)).map (Value.substEmpty γ) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun t _ =>
          (Value.mapOptLifetimes_shiftLft (fun α => some (Lifetime.substEmpty γ α)) t 0).symm)
      have ht := ih hn.2.2 hbt (τs := τs.map (Value.shiftLft 0)) hlen'
      simp only [Value.substEmpty_eq] at ht
      simp only [Value.substDecl, hα', hτ']
      simp only [Value.substEmpty_eq, Value.mapOptLifetimes, ht]
      congr 1
      · simp only [LftVarConstraint.mapFree, TypeDecl.substConstraints]
        rw [List.map_map]
        refine List.map_congr_left (fun c hc => ?_)
        have hfr : ∀ x, x ∈ LftVar.freeLifetimes c.shorter ∨ x ∈ LftVar.freeLifetimes c.longer →
            x ∈ T_d.boundLifetimes := fun x hx =>
          hbC (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, hx⟩)
        simp only [Function.comp_apply, hopt hlen' c.shorter (hn.1 c hc).1
          (fun x hx => hfr x (Or.inl hx)), hopt hlen' c.longer (hn.1 c hc).2
          (fun x hx => hfr x (Or.inr hx))]
      · rw [List.map_map]
        exact List.map_congr_left (fun t' ht' => by
          simpa only [Function.comp_apply, Value.substEmpty_eq] using
            ihs t' ht' (hn.2.1 t' ht') (hlist ht' hbs) (τs := τs.map (Value.shiftLft 0)) hlen')
  | ifThenElse s t₀ t₁ ih₀ ih₁ =>
      intro hn hb αs τs hlen
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₀, hb₁⟩ := hsub hb
      have h₀ := ih₀ hn.1 hb₀ (τs := τs) hlen
      have h₁ := ih₁ hn.2 hb₁ (τs := τs) hlen
      simp only [Value.substEmpty_eq] at h₀ h₁
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, h₀, h₁]

private theorem Value.substDecl_substEmpty {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Value} {γ : Lifetime} (hlen : αs.length = T_d.lifetimes.length)
    (τ : Value) (hn : τ.noEmptyLifetime) (hb : τ.allLifetimes ⊆ T_d.boundLifetimes) :
    (τ.substDecl T_d αs τs).substEmpty γ =
      τ.substDecl T_d (αs.map (substEmptyOpt γ)) (τs.map (Value.substEmpty γ)) :=
  Value.substDecl_substEmpty_aux τ hn hb hlen

/-- The type arguments of a declaration resolve the type variables it binds. -/
private theorem TypeDecl.tyArg_of_name {T_d : TypeDecl} {τs : List Value} {i : Nat}
    (hi : i < T_d.typeVars.length) (hlen : T_d.typeVars.length = τs.length) :
    ∃ τ ∈ τs, (T_d.tyArg τs (T_d.typeVars[i]).name).getD (.var (T_d.typeVars[i]).name) = τ := by
  unfold TypeDecl.tyArg
  cases hfind : T_d.typeVars.findIdx? (fun b => b.name = (T_d.typeVars[i]).name) with
  | none =>
      exact absurd (List.findIdx?_eq_none_iff.mp hfind _ (List.getElem_mem hi)) (by simp)
  | some j =>
      have hj : j < τs.length := by
        rw [← hlen]
        exact (List.findIdx?_eq_some_iff_getElem.mp hfind).1
      exact ⟨τs[j], List.getElem_mem hj, by simp [List.getElem?_eq_getElem hj]⟩

/-- A type variable callable in `T_d.tyVarCtxAllCallable` is bound by `T_d`. -/
private theorem TypeDecl.tyVarCallable_allCallable {T_d : TypeDecl} {a : String}
    (h : TyVarCallable T_d.tyVarCtxAllCallable a) :
    ∃ i, ∃ hi : i < T_d.typeVars.length, (T_d.typeVars[i]).name = a := by
  simp only [TyVarCallable, TypeDecl.tyVarCtxAllCallable, TypeDecl.tyVarCtx,
    Set.mem_union, Set.mem_ofPred_eq] at h
  rcases h with ((⟨i, hi, -, -, -, he⟩ | ⟨i, hi, -, he⟩) | ⟨i, hi, he⟩)
  · exact ⟨i, hi, (congrArg TyVarConstraint.name he).symm⟩
  · exact ⟨i, hi, (congrArg TyVarConstraint.name he).symm⟩
  · exact ⟨i, hi, (congrArg TyVarConstraint.name he).symm⟩

/-- `P`, extended to bound lifetimes: the liveness predicate used for
    callability, where a bound lifetime is live if and only if it refers to an
    enclosing function-pointer binder (`A` lists their arities). -/
def LftVar.orBound (P : Option LftVar → Prop) : Option LftVar → List Nat → Prop
  | some (.bound b), A => LftVar.LC A (some (.bound b))
  | some (.free α), _ => P (some (.free α))
  | none, _ => P none

/-- A lifetime satisfying `P` up to bound lifetimes, at top level, satisfies
    `P`. -/
theorem LftVar.orBound_of_LC {P : Option LftVar → Prop} {α : Option LftVar}
    (h : LftVar.orBound P α []) : P α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · exact h
  · exact h
  · simp [LftVar.orBound, LftVar.LC] at h

theorem LftLiveOrBound_eq_orBound (Γ : LftCtx) :
    (LftLiveOrBound Γ · ·) = LftVar.orBound (LftLiveOrBound Γ · []) := by
  funext α A
  rcases α with _ | (a | b)
  · rfl
  · rfl
  · rfl

theorem LftVar.orBound_map_shift {P : Option LftVar → Prop} {c : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') {α : Option LftVar} (h : LftVar.orBound P α A) :
    LftVar.orBound P (α.map (LftVar.shift c)) A' := by
  rcases α with _ | (a | ⟨d, i⟩)
  · exact h
  · exact h
  · have hd := hA d
    by_cases hc : c ≤ d
    · simp only [hc, if_true] at hd
      simp only [Option.map_some, LftVar.shift, hc, if_true]
      simp only [LftVar.orBound, LftVar.LC, ← hd]
      exact h
    · simp only [hc, if_false] at hd
      simp only [Option.map_some, LftVar.shift, hc, if_false]
      simp only [LftVar.orBound, LftVar.LC, ← hd]
      exact h

/-- Callability with bound lifetimes live is preserved by shifting. -/
theorem Value.CallableAt.shiftLft {D : DeclCtx} {Δ : TyVarCtx}
    {P : Option LftVar → Prop} (τ : Value) :
    ∀ c A A', ShiftArities c A A' → τ.CallableAt D Δ (LftVar.orBound P) A →
      (τ.shiftLft c).CallableAt D Δ (LftVar.orBound P) A' := by
  induction τ using Value.induct with
  | lit => intro _ _ _ _ _; simp only [Value.shiftLft, Value.CallableAt]
  | var => intro _ _ _ _ h; simpa only [Value.shiftLft, Value.CallableAt] using h
  | symbolic | mutLoan | shrLoan | resLoan | resBorrow | bot | ifThenElse =>
      intro _ _ _ _ h; simp only [Value.CallableAt] at h
  | tuple τs ih =>
      intro c A A' hA h
      simp only [Value.CallableAt] at h
      simp only [Value.shiftLft, Value.CallableAt, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ c A A' hA (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro c A A' hA h
      simp only [Value.CallableAt] at h
      simp only [Value.shiftLft, Value.CallableAt]
      exact ⟨LftVar.orBound_map_shift hA h.1, ihp c A A' hA h.2.1, ihc c A A' hA h.2.2⟩
  | shrBorrow α τ ih =>
      intro c A A' hA h
      simp only [Value.CallableAt] at h
      simp only [Value.shiftLft, Value.CallableAt]
      exact ⟨LftVar.orBound_map_shift hA h.1, ih c A A' hA h.2⟩
  | box τ ih =>
      intro c A A' hA h
      simp only [Value.CallableAt] at h
      simp only [Value.shiftLft, Value.CallableAt]
      exact ih c A A' hA h
  | adt T αs τs ih =>
      intro c A A' hA h
      simp only [Value.CallableAt] at h
      obtain ⟨T_d, hT, hC, hα, hτ⟩ := h
      simp only [Value.shiftLft, Value.CallableAt, List.mem_map]
      refine ⟨T_d, hT, hC, ?_, ?_⟩
      · rintro _ ⟨α, hα', rfl⟩
        exact LftVar.orBound_map_shift hA (hα α hα')
      · rintro _ ⟨τ, hτ', rfl⟩
        exact ih τ hτ' c A A' hA (hτ τ hτ')
  | cons T n τs υs _ ihυ =>
      intro c A A' hA h
      simp only [Value.CallableAt] at h
      simp only [Value.shiftLft, Value.CallableAt, List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ c A A' hA (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro c A A' hA h
      simp only [Value.CallableAt] at h
      simp only [Value.shiftLft, Value.CallableAt, List.mem_map]
      refine ⟨?_, ih (c + 1) _ _ hA.cons h.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (c + 1) _ _ hA.cons (h.1 τ' hτ')

/-- Instantiating a callable declared type at callable arguments yields a callable
    type, for any liveness predicate satisfied by the lifetime arguments (bound
    lifetimes being live). -/
private theorem Value.CallableAt.substDecl_aux {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hc : T_d.Consistent) {P : Option LftVar → Prop} :
    ∀ (t : Value) {A : List Nat},
      t.CallableAt D T_d.tyVarCtxAllCallable (LftLiveOrBound (T_d.lftCtx hc) · ·) A →
      ∀ {αs : List (Option LftVar)} {τs : List Value},
      αs.length = T_d.lifetimes.length → T_d.typeVars.length = τs.length →
      (∀ α ∈ αs, LftVar.orBound P α A) → (∀ τ ∈ τs, τ.CallableAt D Δ (LftVar.orBound P) A) →
      (t.substDecl T_d αs τs).CallableAt D Δ (LftVar.orBound P) A := by
  have hlft : ∀ {A : List Nat} {αs : List (Option LftVar)}, αs.length = T_d.lifetimes.length →
      (∀ α ∈ αs, LftVar.orBound P α A) → ∀ a : Option LftVar,
      LftLiveOrBound (T_d.lftCtx hc) a A → LftVar.orBound P (T_d.substLftVar αs a) A := by
    intro A αs hlenα hα a ha
    rcases a with _ | (x | b)
    · exact ha.elim
    · have hx : x ∈ T_d.boundLifetimes := ha
      have hx' : ∃ b ∈ T_d.lifetimes, b.name = x := by
        simpa [TypeDecl.boundLifetimes] using hx
      obtain ⟨b, hb, hbx⟩ := hx'
      simp only [TypeDecl.substLftVar, TypeDecl.lftArg]
      cases hfind : T_d.lifetimes.findIdx? (fun b => b.name = x) with
      | none => exact absurd (List.findIdx?_eq_none_iff.mp hfind b hb) (by simp [hbx])
      | some i =>
          have hi : i < αs.length := by
            rw [hlenα]
            exact (List.findIdx?_eq_some_iff_getElem.mp hfind).1
          simp only [List.getElem?_eq_getElem hi, Option.getD_some]
          exact hα _ (List.getElem_mem hi)
    · simp only [TypeDecl.substLftVar]
      exact ha
  intro t
  induction t using Value.induct with
  | lit => intros; simp only [Value.substDecl, Value.CallableAt]
  | symbolic | mutLoan | shrLoan | resLoan | resBorrow | bot | ifThenElse =>
      intro _ h; simp only [Value.CallableAt] at h
  | var a =>
      intro _ h αs τs _ hlenτ _ hτ
      simp only [Value.CallableAt] at h
      obtain ⟨i, hi, rfl⟩ := TypeDecl.tyVarCallable_allCallable h
      obtain ⟨τ, hmem, heq⟩ := TypeDecl.tyArg_of_name (τs := τs) hi hlenτ
      simp only [Value.substDecl, heq]
      exact hτ τ hmem
  | tuple ts ih =>
      intro _ h αs τs hlenα hlenτ hα hτ
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      rintro _ ⟨t, ht, rfl⟩
      exact ih t ht (h t ht) hlenα hlenτ hα hτ
  | mutBorrow α p c ihp ihc =>
      intro _ h αs τs hlenα hlenτ hα hτ
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt]
      exact ⟨hlft hlenα hα α h.1, ihp h.2.1 hlenα hlenτ hα hτ, ihc h.2.2 hlenα hlenτ hα hτ⟩
  | shrBorrow α t ih =>
      intro _ h αs τs hlenα hlenτ hα hτ
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt]
      exact ⟨hlft hlenα hα α h.1, ih h.2 hlenα hlenτ hα hτ⟩
  | box t ih =>
      intro _ h αs τs hlenα hlenτ hα hτ
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt]
      exact ih h hlenα hlenτ hα hτ
  | adt U βs ts ih =>
      intro _ h αs τs hlenα hlenτ hα hτ
      simp only [Value.CallableAt] at h
      obtain ⟨U_d, hU, hcal, hβ, hts⟩ := h
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      refine ⟨U_d, hU, hcal, ?_, ?_⟩
      · rintro _ ⟨β, hβm, rfl⟩
        exact hlft hlenα hα β (hβ β hβm)
      · rintro _ ⟨t, ht, rfl⟩
        exact ih t ht (hts t ht) hlenα hlenτ hα hτ
  | cons U n ts us _ ihu =>
      intro _ h αs τs hlenα hlenτ hα hτ
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      exact ihu u hu (h u hu) hlenα hlenτ hα hτ
  | fnPtr n C ts t ihs ih =>
      intro A h αs τs hlenα hlenτ hα hτ
      simp only [Value.CallableAt] at h
      have hlenα' : (αs.map (·.map (LftVar.shift 0))).length = T_d.lifetimes.length := by
        simpa using hlenα
      have hlenτ' : T_d.typeVars.length = (τs.map (Value.shiftLft 0)).length := by
        simpa using hlenτ
      have hα' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), LftVar.orBound P α (n :: A) := by
        simp only [List.mem_map]
        rintro _ ⟨α, hα'', rfl⟩
        exact LftVar.orBound_map_shift (ShiftArities.zero n A) (hα α hα'')
      have hτ' : ∀ τ ∈ τs.map (Value.shiftLft 0),
          τ.CallableAt D Δ (LftVar.orBound P) (n :: A) := by
        simp only [List.mem_map]
        rintro _ ⟨τ, hτ'', rfl⟩
        exact Value.CallableAt.shiftLft τ 0 _ _ (ShiftArities.zero n A) (hτ τ hτ'')
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      refine ⟨?_, ih h.2 hlenα' hlenτ' hα' hτ'⟩
      rintro _ ⟨t', ht', rfl⟩
      exact ihs t' ht' (h.1 t' ht') hlenα' hlenτ' hα' hτ'

private theorem Value.CallableAt.substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hc : T_d.Consistent) {P : Option LftVar → Prop}
    {αs : List (Option LftVar)} {τs : List Value}
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : T_d.typeVars.length = τs.length)
    (hα : ∀ α ∈ αs, LftVar.orBound P α [])
    (hτ : ∀ τ ∈ τs, τ.CallableAt D Δ (LftVar.orBound P)) (t : Value)
    (ht : t.CallableAt D T_d.tyVarCtxAllCallable (LftLiveOrBound (T_d.lftCtx hc) · ·)) :
    (t.substDecl T_d αs τs).CallableAt D Δ (LftVar.orBound P) :=
  Value.CallableAt.substDecl_aux hc t ht hlenα hlenτ hα hτ

/-- The fields of a `has Callable` ADT instantiated at callable arguments are
    callable. -/
private theorem TypeDecl.fieldTypes_callable {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) (hcal : T_d.hasCallable = true)
    {Δ : TyVarCtx} {P : Option LftVar → Prop} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value}
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : T_d.typeVars.length = τs.length)
    (hα : ∀ α ∈ αs, LftVar.orBound P α [])
    (hτ : ∀ τ ∈ τs, τ.CallableAt D Δ (LftVar.orBound P)) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.CallableAt D Δ (LftVar.orBound P) := by
  obtain ⟨hcons, -, -, -, hwfc, -⟩ := hD.1 T T_d hT
  intro τ hτ
  simp only [TypeDecl.fieldTypes, List.mem_map] at hτ
  obtain ⟨t, ht, rfl⟩ := hτ
  unfold TypeDecl.ctor at ht
  cases hc : T_d.constructors[n]? with
  | none => simp [hc] at ht
  | some C =>
      rw [hc, Option.getD_some] at ht
      exact Value.CallableAt.substDecl hcons hlenα hlenτ hα hτ t
        (hwfc hcal C (List.mem_of_getElem? hc) t ht)

/-! ### Unfolding `∅ ↦ γ` -/

section unfold
variable (γ : Lifetime)
private theorem Value.substEmpty_fnPtr (n : Nat) (C : List LftVarConstraint) (ts : List Value)
    (t : Value) :
    (Value.fnPtr n C ts t).substEmpty γ =
      .fnPtr n (LftVarConstraint.mapFree (fun α => some (Lifetime.substEmpty γ α)) C)
        (ts.map (Value.substEmpty γ)) (t.substEmpty γ) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
  rfl
end unfold

/-! ### Callable and well-formed endpoints -/

/-- Callable (with liveness predicate `P`, bound lifetimes being live) and well
    formed. -/
abbrev CallWF (D : DeclCtx) (Δ : TyVarCtx) (P : Option LftVar → Prop) (x : Value) : Prop :=
  x.CallableAt D Δ (LftVar.orBound P) ∧ x.WellFormed D Δ

section CallWF
variable {D : DeclCtx} {Δ : TyVarCtx} {P : Option LftVar → Prop}

private theorem CallWF.mutBorrow {α : Option LftVar} {p c : Value}
    (h : CallWF D Δ P (.mutBorrow α p c)) : P α ∧ CallWF D Δ P p ∧ CallWF D Δ P c := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨-, hwp, hwc, hlc⟩ := Value.WellFormed.mutBorrow_iff.mp hw
  exact ⟨LftVar.orBound_of_LC hc.1, ⟨hc.2.1, hwp⟩, ⟨hc.2.2, hwc⟩⟩

private theorem CallWF.shrBorrow {α : Option LftVar} {t : Value}
    (h : CallWF D Δ P (.shrBorrow α t)) : P α ∧ CallWF D Δ P t := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨hwt, hlc⟩ := Value.WellFormed.shrBorrow_iff.mp hw
  exact ⟨LftVar.orBound_of_LC hc.1, hc.2, hwt⟩

private theorem CallWF.box {t : Value} (h : CallWF D Δ P (.box t)) : CallWF D Δ P t := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  exact ⟨hc, Value.WellFormed.box_iff.mp hw⟩

private theorem CallWF.tuple {ts : List Value} (h : CallWF D Δ P (.tuple ts)) :
    ∀ t ∈ ts, CallWF D Δ P t := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  exact fun t ht => ⟨hc t ht, Value.WellFormed.tuple_iff.mp hw t ht⟩

private theorem CallWF.cons {T : String} {n : Nat} {ms us : List Value}
    (h : CallWF D Δ P (.cons T n ms us)) :
    (∀ u ∈ us, CallWF D Δ P u) ∧ (∀ m ∈ ms, m.WellFormed D Δ) := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨hwm, -, hwu⟩ := Value.WellFormed.cons_iff.mp hw
  exact ⟨fun u hu => ⟨hc u hu, hwu u hu⟩, hwm⟩

private theorem CallWF.adt {T : String} {αs : List (Option LftVar)} {ts : List Value}
    (h : CallWF D Δ P (.adt T αs ts)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.hasCallable = true ∧ (∀ α ∈ αs, P α) ∧
      (∀ t ∈ ts, CallWF D Δ P t) ∧ T_d.lifetimes.length = αs.length ∧
      T_d.typeVars.length = ts.length := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨T_d, hT, hcal, hα, hts⟩ := hc
  obtain ⟨⟨T_d', hT', hlα, hlτ⟩, hargs, hlc⟩ := Value.WellFormed.adt_iff.mp hw
  cases hT.unique hT'
  exact ⟨T_d, hT, hcal, fun α hα' => LftVar.orBound_of_LC (hα α hα'),
    fun t ht => ⟨hts t ht, hargs t ht⟩, hlα, hlτ⟩

theorem CallWF.fields (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {ts : List Value} (hT : D.HasTypeDecl T T_d)
    (h : CallWF D Δ P (.adt T αs ts)) :
    ∀ k (hk : k < (T_d.fieldTypes n αs ts).length), CallWF D Δ P (T_d.fieldTypes n αs ts)[k] := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨T_d', hT', hcal, hα, hts⟩ := hc
  obtain ⟨⟨T_d'', hT'', hlα, hlτ⟩, -, -⟩ := Value.WellFormed.adt_iff.mp hw
  cases hT.unique hT'
  cases hT.unique hT''
  intro k hk
  exact ⟨TypeDecl.fieldTypes_callable hD hT hcal hlα.symm hlτ hα hts _
    (List.getElem_mem hk), TypeDecl.fieldTypes_wellFormed hD hT hw k hk⟩

private theorem CallWF.not_mutLoan {α : Option LftVar} {t : Value} :
    ¬ CallWF D Δ P (.mutLoan α t) := fun ⟨hc, _⟩ => by simp only [Value.CallableAt] at hc
private theorem CallWF.not_shrLoan {α : Option LftVar} {t : Value} :
    ¬ CallWF D Δ P (.shrLoan α t) := fun ⟨hc, _⟩ => by simp only [Value.CallableAt] at hc
private theorem CallWF.not_resBorrow {α β : Option LftVar} {p f : Value} :
    ¬ CallWF D Δ P (.resBorrow α p β f) := fun ⟨hc, _⟩ => by
  simp only [Value.CallableAt] at hc
private theorem CallWF.not_resLoan {α β : Option LftVar} {p c f : Value} :
    ¬ CallWF D Δ P (.resLoan α p c β f) := fun ⟨hc, _⟩ => by
  simp only [Value.CallableAt] at hc
private theorem CallWF.not_bot {t : Value} : ¬ CallWF D Δ P (.bot t) := fun ⟨hc, _⟩ => by
  simp only [Value.CallableAt] at hc
private theorem CallWF.not_symbolic {s : SymbolId} {l : Literal.Ty} :
    ¬ CallWF D Δ P (.symbolic s l) := fun ⟨hc, _⟩ => by simp only [Value.CallableAt] at hc
private theorem CallWF.not_ifThenElse {s : SymbolId} {t₀ t₁ : Value} :
    ¬ CallWF D Δ P (.ifThenElse s t₀ t₁) := fun ⟨hc, _⟩ => by
  simp only [Value.CallableAt] at hc

end CallWF

/-- The bound constraints of a well-formed function commute with `∅ ↦ γ`. -/
private theorem FunDecl.boundConstraints_substEmpty {D : DeclCtx} (hD : D.WellFormed)
    {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {αs : List (Option LftVar)}
    {γ : Lifetime} (hlen : αs.length = f_d.lifetimes.length) :
    LftVarConstraint.mapFree (fun α => some (Lifetime.substEmpty γ α)) (f_d.boundConstraints αs) =
      f_d.boundConstraints (αs.map (substEmptyOpt γ)) := by
  have hc := FunDecl.WellFormed.validLftCtx (hD.2 f f_d hf)
  have hlen' : αs.length = f_d.binders.lifetimes.length := by
    simp [FunDecl.binders, hlen]
  have harg : ∀ x ∈ f_d.lifetimes, substEmptyOpt γ (f_d.binders.lftArg αs x) =
      f_d.binders.lftArg (αs.map (substEmptyOpt γ)) x := fun x hx =>
    TypeDecl.lftArg_substEmpty hlen'
      (by simpa [TypeDecl.boundLifetimes, FunDecl.binders, Function.comp_def] using hx)
  have hb : ∀ x : Option LftVar, LftVar.isBound (substEmptyOpt γ x) = LftVar.isBound x := by
    intro x
    rcases x with _ | (a | b)
    · rfl
    · rfl
    · rfl
  have hinst : ∀ c ∈ f_d.lifetimeConstraints,
      (⟨substEmptyOpt γ (f_d.binders.lftArg αs c.shorter),
        substEmptyOpt γ (f_d.binders.lftArg αs c.longer)⟩ : LftVarConstraint) =
      ⟨f_d.binders.lftArg (αs.map (substEmptyOpt γ)) c.shorter,
        f_d.binders.lftArg (αs.map (substEmptyOpt γ)) c.longer⟩ := fun c hcm => by
    rw [harg _ (hc c hcm).1, harg _ (hc c hcm).2]
  simp only [LftVarConstraint.mapFree, FunDecl.boundConstraints, FunDecl.instConstraints,
    List.filter_map, List.map_map]
  have hf' : (f_d.lifetimeConstraints.filter (LftVarConstraint.hasBound ∘ fun c₀ =>
        (⟨f_d.binders.lftArg (αs.map (substEmptyOpt γ)) c₀.shorter,
          f_d.binders.lftArg (αs.map (substEmptyOpt γ)) c₀.longer⟩ : LftVarConstraint))) =
      f_d.lifetimeConstraints.filter (LftVarConstraint.hasBound ∘ fun c₀ =>
        (⟨f_d.binders.lftArg αs c₀.shorter, f_d.binders.lftArg αs c₀.longer⟩ :
          LftVarConstraint)) := by
    refine List.filter_congr (fun c hcm => ?_)
    simp only [Function.comp_apply, LftVarConstraint.hasBound]
    rw [← harg _ (hc c hcm).1, ← harg _ (hc c hcm).2, hb, hb]
  rw [hf']
  refine List.map_congr_left (fun c hcm => ?_)
  exact hinst c (List.mem_of_mem_filter hcm)

/-- The instantiated signature of a well-formed function commutes with `∅ ↦ γ`. -/
theorem FunDecl.sig_substEmpty {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {n : Nat} {αs : List (Option LftVar)}
    {τs : List Value} {γ : Lifetime} (hlen : αs.length = f_d.lifetimes.length) :
    (f_d.sig n αs τs).type.substEmpty γ =
      (f_d.sig n (αs.map (substEmptyOpt γ)) (τs.map (Value.substEmpty γ))).type := by
  have hwf := hD.2 f f_d hf
  have hbound := hwf.2.2.2.2.1
  have hne := hwf.2.2.2.2.2.2.2.2.2.2.2.1
  have hlen' : αs.length = f_d.binders.lifetimes.length := by
    simp [FunDecl.binders, hlen]
  have hb : f_d.binders.boundLifetimes = f_d.lifetimes.toFinset := by
    simp [TypeDecl.boundLifetimes, FunDecl.binders, Function.comp_def]
  have hsig : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders αs τs).substEmpty γ =
        τ.substDecl f_d.binders (αs.map (substEmptyOpt γ)) (τs.map (Value.substEmpty γ)) :=
    fun τ hτ => Value.substDecl_substEmpty hlen' τ (hne τ hτ) (hb ▸ (hbound τ hτ).1)
  simp only [FunDecl.sig, Value.substEmpty_fnPtr, List.map_map,
    FunDecl.boundConstraints_substEmpty hD hf hlen]
  congr 1
  · refine List.map_congr_left (fun p hp => ?_)
    exact hsig p.2 (List.mem_append_left _ (List.mem_map_of_mem hp))
  · exact hsig _ (List.mem_append_right _ (List.mem_singleton_self _))

/-! ### Folded structure comparison in the core judgements -/

/-- The proof-only `adtStructAdt` comparison is derivable in core subtyping (an
    unfold/refold round trip). -/
private theorem Subtype.adtStructAdt_core {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {αs αs' : List (Option LftVar)}
    {τs τs' : List Value} (he₀ : v₀ = .adt T αs τs) (he₁ : v₁ = .adt T αs' τs')
    (hd : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hlenα : αs.length = T_d.lifetimes.length) (hlenα' : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (h : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
      Subtype D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k]
        ((T_d.fieldTypes 0 αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) :
    Subtype D Δ Γ Α v₀ v₁ := by
  have hu : Subtype D Δ Γ Α v₀ (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
    .adtStruct he₀ rfl hd hlenα hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
  have hn : 0 < T_d.constructors.length := by omega
  have hlenf : (T_d.fieldTypes 0 αs τs).length = (T_d.fieldTypes 0 αs' τs').length := by
    simp only [TypeDecl.fieldTypes, List.length_map]
  exact .transRule hu (.consAdt rfl he₁ hd hlenα' hlenτ hc hn rfl hlenf h)

/-- `Subtype.adtStructAdt_core` for shared subtyping. -/
private theorem SharedSubtype.adtStructAdt_core {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {αs αs' : List (Option LftVar)}
    {τs τs' : List Value} (he₀ : v₀ = .adt T αs τs) (he₁ : v₁ = .adt T αs' τs')
    (hd : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hlenα : αs.length = T_d.lifetimes.length) (hlenα' : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (h : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
      SharedSubtype D Δ Γ (T_d.fieldTypes 0 αs τs)[k]
        ((T_d.fieldTypes 0 αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) :
    SharedSubtype D Δ Γ v₀ v₁ := by
  have hu : SharedSubtype D Δ Γ v₀ (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
    .adtStruct he₀ rfl hd hlenα hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
  have hn : 0 < T_d.constructors.length := by omega
  have hlenf : (T_d.fieldTypes 0 αs τs).length = (T_d.fieldTypes 0 αs' τs').length := by
    simp only [TypeDecl.fieldTypes, List.length_map]
  exact .transRule hu (.consAdt rfl he₁ hd hlenα' hlenτ hc hn rfl hlenf h)
/-! ### Shared subtyping between callable types is regular subtyping -/

mutual

/-- **Lemma (R).** Between callable endpoints, a deep trans-free shared
    derivation is a deep trans-free regular derivation, at every enclosing-loan
    set. Every shared rule without an exact regular counterpart has a loan, a
    reservation, `⊥`, a symbolic value or a conditional at one of its endpoints,
    and none of these is callable; the remaining rules are mirrored, and their
    premises relate callable components. -/
theorem SharedDTF.toSubtypeDTF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} :
    SharedDTF D Δ Γ a b → ∀ {P P' : Option LftVar → Prop},
      CallWF D Δ P a → CallWF D Δ P' b → ∀ Α, SubtypeDTF D Δ Γ Α a b
  | .refl he => fun _ _ _ => .refl he
  | .literalValue he₀ he₁ => fun _ _ _ => .literalValue he₀ he₁
  | .mutBorrow he₀ he₁ hl hp hc => by
      intro hs ht Α
      subst he₀ he₁
      obtain ⟨-, hsp, hsc⟩ := hs.mutBorrow
      obtain ⟨-, htp, htc⟩ := ht.mutBorrow
      exact .mutBorrow rfl rfl hl (SharedDTF.toSubtypeDTF hD hp htp hsp ∅)
        (SharedDTF.toSubtypeDTF hD hc hsc htc _)
  | .shrBorrow he₀ he₁ hl h => fun _ _ _ => .shrBorrow he₀ he₁ hl h
  | .mutLoan he₀ _ _ _ | .mutLoanDeadLeft he₀ _ _ _ => by
      intro hs _ _
      subst he₀
      exact absurd hs CallWF.not_mutLoan
  | .shrLoan he₀ _ _ | .shrLoanLeft he₀ _ _ => by
      intro hs _ _
      subst he₀
      exact absurd hs CallWF.not_shrLoan
  | .resLoan he₀ _ _ _ _ _ _ | .resLoanLeft he₀ _ _ _ => by
      intro hs _ _
      subst he₀
      exact absurd hs CallWF.not_resLoan
  | .resBorrow he₀ _ _ _ _ _ | .resBorrowLeft he₀ _ _ => by
      intro hs _ _
      subst he₀
      exact absurd hs CallWF.not_resBorrow
  | .symbolicElim he₀ _ | .symbolicSubtype he₀ _ _ | .symbolicLeft he₀ _ => by
      intro hs _ _
      subst he₀
      exact absurd hs CallWF.not_symbolic
  | .ifThenElse he₀ _ _ _ => by
      intro hs _ _
      subst he₀
      exact absurd hs CallWF.not_ifThenElse
  | .resBorrowRightF he₁ _ => by
      intro _ ht _
      subst he₁
      exact absurd ht CallWF.not_resBorrow
  | .resLoanRightF he₁ _ _ _ _ => by
      intro _ ht _
      subst he₁
      exact absurd ht CallWF.not_resLoan
  | .bot _ he₁ _ => by
      intro _ ht _
      subst he₁
      exact absurd ht CallWF.not_bot
  | .mutLoanRight _ he₁ _ => by
      intro _ ht _
      subst he₁
      exact absurd ht CallWF.not_mutLoan
  | .shrLoanRight _ he₁ _ => by
      intro _ ht _
      subst he₁
      exact absurd ht CallWF.not_shrLoan
  | .box he₀ he₁ h => by
      intro hs ht Α
      subst he₀ he₁
      exact .box rfl rfl (SharedDTF.toSubtypeDTF hD h hs.box ht.box Α)
  | .tuple (τs := τs) he₀ he₁ hlen h => by
      intro hs ht Α
      subst he₀ he₁
      exact .tuple rfl rfl hlen (fun i hi =>
        SharedDTF.toSubtypeDTF hD (h i hi) (hs.tuple _ (List.getElem_mem hi))
          (ht.tuple _ (List.getElem_mem (hlen ▸ hi))) Α)
  | .adt he₀ he₁ hd hlenα hα hlenτ hsh => by
      intro hs ht _
      subst he₀ he₁
      obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
      obtain ⟨-, -, -, -, htτ, -, -⟩ := ht.adt
      exact .adt rfl rfl hd hlenα hα hlenτ (fun j hj =>
        SharedVDTF.toSubtypeVDTF hD (hsh j hj) (hsτ _ (List.getElem_mem hj))
          (htτ _ (List.getElem_mem (hlenτ ▸ hj))))
  | .cons he₀ he₁ hlenτ hc hlenυ h => by
      intro hs ht Α
      subst he₀ he₁
      obtain ⟨hsυ, -⟩ := hs.cons
      obtain ⟨htυ, -⟩ := ht.cons
      exact .cons rfl rfl hlenτ hc hlenυ (fun k hk =>
        SharedDTF.toSubtypeDTF hD (h k hk) (hsυ _ (List.getElem_mem hk))
          (htυ _ (List.getElem_mem (hlenυ ▸ hk))) Α)
  | .consAdt (n := n) he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h => by
      have ih := fun k hk => @SharedDTF.toSubtypeDTF D hD Δ Γ _ _ (h k hk)
      intro hs ht Α
      subst he₀ he₁ hτf
      obtain ⟨hsυ, -⟩ := hs.cons
      have htf := CallWF.fields hD (n := n) hd ht
      exact .consAdt rfl rfl hd hlenα hlenτ hc hn rfl hlenυ (fun k hk =>
        ih k hk (hsυ _ (List.getElem_mem hk)) (htf k (hlenυ ▸ hk)) Α)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h => by
      have ih := fun k hk => @SharedDTF.toSubtypeDTF D hD Δ Γ _ _ (h k hk)
      intro hs ht Α
      subst he₀ he₁ hτf
      have hsf := CallWF.fields hD (n := 0) hd hs
      obtain ⟨htυ, -⟩ := ht.cons
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ (fun k hk =>
        ih k hk (hsf k hk) (htυ _ (List.getElem_mem (hlenυ ▸ hk))) Α)
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h => by
      intro hs ht Α
      subst he₀ he₁
      have hsf := CallWF.fields hD (n := 0) hd hs
      have htf := CallWF.fields hD (n := 0) hd ht
      exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc (fun k hk =>
        SharedDTF.toSubtypeDTF hD (h k hk) (hsf k hk) (htf k _) Α)
  | .fnPtr .. =>
    /- TODO(HR, blocker B8): the DeepTF `fnPtr` case wraps an opaque core
       `SharedSubtype` derivation. F-open (`SharedSubtype.fnPtr_open_of_LCv`,
       HR/FOpen.lean) turns it into the premises of `SharedSubtype-FnPtr`; the
       constraint premise carries over to `Subtype-FnPtr` unchanged, and the
       opened inputs/output are callable (bound lifetimes become the fresh,
       live `βs`). What is missing is the recursive conversion of those opened
       *core* shared premises: re-normalizing them (`toDeepTFRec`) and calling
       this lemma again has no decreasing measure, since the `consAdt` /
       `adtStruct` / `adtStructAdt` cases unfold declared fields, which may be
       larger than the endpoints (recursive `has Callable` types). The statement
       is believed true (every shared rule between callable types is mirrored);
       a proof needs a trans-free form whose `fnPtr` premises are themselves
       deep (cut of two `fnPtr` steps by `FnPtrPremS.trans`), so that the
       recursion is structural. -/
    sorry

/-- The variance-indexed companion of `SharedDTF.toSubtypeDTF`. -/
theorem SharedVDTF.toSubtypeVDTF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {q : Variance} {a b : Value} :
    SharedVDTF D Δ Γ q a b → ∀ {P P' : Option LftVar → Prop},
      CallWF D Δ P a → CallWF D Δ P' b → SubtypeVDTF D Δ Γ q a b
  | .covariant h => fun hs ht => .covariant (SharedDTF.toSubtypeDTF hD h hs ht ∅)
  | .contravariant h => fun hs ht => .contravariant (SharedDTF.toSubtypeDTF hD h ht hs ∅)
  | .invariant h h' => fun hs ht =>
      .invariant (SharedDTF.toSubtypeDTF hD h hs ht ∅) (SharedDTF.toSubtypeDTF hD h' ht hs ∅)

end

end BorrowCheck.BC

end
