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
  | some (.bound b), A => LftVar.ClosedIn A (some (.bound b))
  | some (.free α), _ => P (some (.free α))
  | none, _ => P none

/-- A lifetime satisfying `P` up to bound lifetimes, at top level, satisfies
    `P`. -/
theorem LftVar.orBound_of_LC {P : Option LftVar → Prop} {α : Option LftVar}
    (h : LftVar.orBound P α []) : P α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · exact h
  · exact h
  · simp [LftVar.orBound, LftVar.ClosedIn] at h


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
      simp only [LftVar.orBound, LftVar.ClosedIn, ← hd]
      exact h
    · simp only [hc, if_false] at hd
      simp only [Option.map_some, LftVar.shift, hc, if_false]
      simp only [LftVar.orBound, LftVar.ClosedIn, ← hd]
      exact h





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
abbrev CallWF (D : DeclCtx) (Δ : TyVarCtx) (P : Option LftVar → Prop) (x : Value) : Prop := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

section CallWF
variable {D : DeclCtx} {Δ : TyVarCtx} {P : Option LftVar → Prop}









end CallWF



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


end BorrowCheck.BC

end
