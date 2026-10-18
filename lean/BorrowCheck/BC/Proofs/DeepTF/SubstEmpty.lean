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

/-- Callable at `Γ` (for the liveness predicate `live`; the binders of function
    pointers are opened at fresh lifetimes, made live, `Value.CallableAt.fnPtr`)
    and well formed. -/
abbrev CallWF (D : DeclCtx) (Δ : TyVarCtx) (live : LftCtx → Option Lifetime → Prop)
    (Γ : LftCtx) (x : Value) : Prop :=
  x.CallableAt (live := live) D Δ Γ ∧ x.WellFormed D Δ

/-! ### Shared subtyping between callable types is regular subtyping -/


/-- A type without loan, reservation, `⊥`, symbolic value or conditional, whose
    ADTs are `has Callable`; under a function-pointer binder, at every opening fresh
    for a cofinite set. Proof-only. -/
inductive Value.NoLoan (D : DeclCtx) : Value → Prop where
  | lit : ∀ {l : Literal.Ty}, Value.NoLoan D (.lit l)
  | var : ∀ {a : String}, Value.NoLoan D (.var a)
  | tuple : ∀ {τs : List Value}, (∀ τ ∈ τs, Value.NoLoan D τ) → Value.NoLoan D (.tuple τs)
  | mutBorrow : ∀ {α : Option LftVar} {p c : Value}, Value.NoLoan D p → Value.NoLoan D c →
      Value.NoLoan D (.mutBorrow α p c)
  | shrBorrow : ∀ {α : Option LftVar} {τ : Value}, Value.NoLoan D τ →
      Value.NoLoan D (.shrBorrow α τ)
  | box : ∀ {τ : Value}, Value.NoLoan D τ → Value.NoLoan D (.box τ)
  | adt : ∀ {T : String} {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Value},
      D.HasTypeDecl T T_d → T_d.hasCallable = true → (∀ τ ∈ τs, Value.NoLoan D τ) →
      Value.NoLoan D (.adt T αs τs)
  | cons : ∀ {T : String} {n : Nat} {τs υs : List Value}, (∀ υ ∈ υs, Value.NoLoan D υ) →
      Value.NoLoan D (.cons T n τs υs)
  | fnPtr : ∀ {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
      (L : Finset Lifetime),
      (∀ βs, Fresh n βs (L ∪ (Value.fnPtr n C τs τ).allLifetimes) →
        ∀ τ' ∈ τs, Value.NoLoan D (τ'.openBody (βs.map some))) →
      (∀ βs, Fresh n βs (L ∪ (Value.fnPtr n C τs τ).allLifetimes) →
        Value.NoLoan D (τ.openBody (βs.map some))) →
      Value.NoLoan D (.fnPtr n C τs τ)

/-- Callable types have no loan (for any liveness predicate invariant under
    renaming), by induction on the number of nodes: the opened components of a
    function pointer are callable at every fresh opening. -/
theorem Value.CallableAt.noLoan_nodes {D : DeclCtx} {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ)) :
    ∀ (N : Nat) (τ : Value), τ.nodes < N → ∀ {Δ : TyVarCtx} {Γ : LftCtx},
      τ.CallableAt D Δ (live := live) Γ → τ.NoLoan D := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
    intro τ hN Δ Γ h
    have h₀ := h
    cases h with
    | lit heq => subst heq; exact .lit
    | var heq _ => subst heq; exact .var
    | tuple heq hτs =>
        subst heq
        simp only [Value.nodes] at hN
        refine .tuple fun τ' hτ' => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
        exact IH _ (by have := Values.nodes_getElem_le _ i hi; omega) (hτs i hi)
    | mutBorrow heq _ hp hc =>
        subst heq
        simp only [Value.nodes] at hN
        exact .mutBorrow (IH _ (by omega) hp) (IH _ (by omega) hc)
    | shrBorrow heq _ hτ =>
        subst heq
        simp only [Value.nodes] at hN
        exact .shrBorrow (IH _ (by omega) hτ)
    | box heq hτ =>
        subst heq
        simp only [Value.nodes] at hN
        exact .box (IH _ (by omega) hτ)
    | adt heq hd hcal _ hτs =>
        subst heq
        simp only [Value.nodes] at hN
        refine .adt hd hcal fun τ' hτ' => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
        exact IH _ (by have := Values.nodes_getElem_le _ i hi; omega) (hτs i hi)
    | cons heq hυs =>
        subst heq
        simp only [Value.nodes] at hN
        refine .cons fun υ hυ => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hυ
        exact IH _ (by have := Values.nodes_getElem_le _ i hi; omega) (hυs i hi)
    | fnPtr heq _ _ _ =>
        subst heq
        simp only [Value.nodes] at hN
        refine .fnPtr Γ.lifetimes (fun βs hfr τ' hτ' => ?_) (fun βs hfr => ?_)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
          exact IH _ (by rw [Value.nodes_openBody]; have := Values.nodes_getElem_le _ i hi; omega)
            ((Value.CallableAt.fnPtr_forall hl h₀ hfr).1 _ (List.getElem_mem hi))
        · exact IH _ (by rw [Value.nodes_openBody]; omega)
            (Value.CallableAt.fnPtr_forall hl h₀ hfr).2

theorem Value.CallableAt.noLoan {D : DeclCtx} {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value} (h : τ.CallableAt D Δ (live := live) Γ) :
    τ.NoLoan D :=
  Value.CallableAt.noLoan_nodes hl (τ.nodes + 1) τ (Nat.lt_succ_self _) h

/-- Instantiating a declared type without loan at type arguments without loan. -/
theorem Value.NoLoan.substDecl {D : DeclCtx} {f : Value} (hf : f.NoLoan D) :
    ∀ {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value},
      (∀ τ ∈ τs, τ.Closed) → (∀ τ ∈ τs, τ.NoLoan D) →
      (f.substDecl T_d (αs.map LftVar.ofOpt) τs).NoLoan D := by
  induction hf with
  | lit => intros; simp only [Value.substDecl]; exact .lit
  | @var a =>
      intro T_d αs τs _ hτ
      simp only [Value.substDecl]
      cases hta : T_d.tyArg τs a with
      | none => exact .var
      | some v => exact hτ v (TypeDecl.tyArg_some_mem hta)
  | tuple _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      refine .tuple fun τ' hτ' => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
      exact ih x hx hc hτ
  | mutBorrow _ _ ihp ihc =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      exact .mutBorrow (ihp hc hτ) (ihc hc hτ)
  | shrBorrow _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      exact .shrBorrow (ih hc hτ)
  | box _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      exact .box (ih hc hτ)
  | adt hd hcal _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      refine .adt hd hcal fun τ' hτ' => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
      exact ih x hx hc hτ
  | cons _ ih =>
      intro T_d αs τs hc hτ
      simp only [Value.substDecl]
      refine .cons fun τ' hτ' => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
      exact ih x hx hc hτ
  | @fnPtr n C fs f₀ L _ _ ihs ih =>
      intro T_d αs τs hc hτ
      obtain ⟨-, hfsv, hf₀v⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
        (τs := fs) (τ := f₀)
      rw [Value.substDecl_fnPtr_eq]
      refine .fnPtr (L ∪ T_d.boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes)
        (fun βs hfr τ' hτ' => ?_) (fun βs hfr => ?_)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ'
        have hT : ∀ γ ∈ βs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
          hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
        have hfr' : Fresh n βs (L ∪ (Value.fnPtr n C fs f₀).allLifetimes) :=
          hfr.mono fun y hy => by simp only [Finset.mem_union] at hy ⊢; tauto
        rw [Value.substDecl_openBody_extendOpt hT
          (fun γ hb hm => hfr.not_mem hb (by
            have := hfsv x hx γ hm
            simp only [Finset.mem_union]; tauto)) αs hc]
        exact ihs βs hfr' x hx hc hτ
      · have hT : ∀ γ ∈ βs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
          hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
        have hfr' : Fresh n βs (L ∪ (Value.fnPtr n C fs f₀).allLifetimes) :=
          hfr.mono fun y hy => by simp only [Finset.mem_union] at hy ⊢; tauto
        rw [Value.substDecl_openBody_extendOpt hT
          (fun γ hb hm => hfr.not_mem hb (by
            have := hf₀v γ hm
            simp only [Finset.mem_union]; tauto)) αs hc]
        exact ih βs hfr' hc hτ

/-- The fields of a `has Callable` ADT instantiated at closed arguments without loan
    have no loan. -/
theorem TypeDecl.fieldTypes_noLoan {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (hcal : T_d.hasCallable = true) {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} (hc : ∀ τ ∈ τs, τ.Closed)
    (hτ : ∀ τ ∈ τs, τ.NoLoan D) : ∀ τ ∈ T_d.fieldTypes n αs τs, τ.NoLoan D := by
  obtain ⟨hcons, -, -, -, hwfc, -⟩ := hD.1 T T_d hd
  intro τ hτm
  simp only [TypeDecl.fieldTypes, List.mem_map] at hτm
  obtain ⟨t, ht, rfl⟩ := hτm
  unfold TypeDecl.ctor at ht
  cases hcn : T_d.constructors[n]? with
  | none => simp [hcn] at ht
  | some Ctor =>
      rw [hcn, Option.getD_some] at ht
      have hcall := hwfc hcal Ctor (List.mem_of_getElem? hcn) t ht
      have hl : ∀ (ρ : Equiv.Perm Lifetime) Γ (α : Option Lifetime), LftLiveNonempty Γ α →
          LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) := by
        intro ρ Γ α h
        rcases α with _ | a
        · exact h.elim
        · exact (LftLive.substLifetimes_iff (ρ := ρ)).mpr h
      exact (Value.CallableAt.noLoan hl hcall).substDecl hc hτ

/-! #### Lemma (R) on the deep trans-free form -/

set_option maxHeartbeats 1000000 in
/-- **Lemma (R)**, on the deep trans-free form: between types without loan, a
    shared derivation is a regular derivation at every enclosing-loan index. -/
theorem SharedDTF.toSubtype_noLoan {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h : SharedDTF D Δ Γ a b) :
    a.NoLoan D → b.NoLoan D → a.WellFormedL D Δ → b.WellFormedL D Δ → a.Closed → b.Closed →
      ∀ Α, Subtype D Δ Γ Α a b := by
  refine SharedDTF.rec
    (motive_1 := fun _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ a b _ => a.NoLoan D → b.NoLoan D → a.WellFormedL D Δ →
      b.WellFormedL D Δ → a.Closed → b.Closed → ∀ Α, Subtype D Δ Γ Α a b)
    (motive_4 := fun Γ q a b _ => a.NoLoan D → b.NoLoan D → a.WellFormedL D Δ →
      b.WellFormedL D Δ → a.Closed → b.Closed → SubtypeV D Δ Γ q a b)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant
    ?srefl ?sliteralValue ?smutBorrow ?sshrBorrow ?smutLoan ?sshrLoan ?sresBorrow ?sresLoan
    ?ssymbolicLeft ?sresBorrowLeft ?sresBorrowRightF ?sresLoanLeft ?sresLoanRightF
    ?sbox ?stuple ?sbot ?smutLoanDeadLeft ?sshrLoanLeft ?smutLoanRight ?sshrLoanRight
    ?sadt ?scons ?sconsAdt ?sadtStruct ?sadtStructAdt ?sfnPtr ?ssymbolicElim
    ?ssymbolicSubtype ?sifThenElse ?scovariant ?scontravariant ?sinvariant h
  case refl | literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft
    | resBorrowLeft | resLoanRight | resBorrowRight | shrLoanSubsumed | box | tuple | bot
    | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt
    | cons | consAdt | adtStruct | adtStructAdt | fnPtr | covariant | contravariant
    | invariant => intros; trivial
  case srefl => intros; rename_i he _ _ _ _ _ _ _; exact .refl he
  case sliteralValue => intros; rename_i he₀ he₁ _ _ _ _ _ _ _; exact .literalValue he₀ he₁
  case smutBorrow =>
    intros; rename_i he₀ he₁ hl _ _ ihp ihc ha hb hw hw' hca hcb Α
    subst he₀ he₁
    cases ha with
    | mutBorrow hap hac =>
      cases hb with
      | mutBorrow hbp hbc =>
        obtain ⟨_, hwp, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
        obtain ⟨_, hwp', hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hw'
        exact .mutBorrow rfl rfl hl (ihp hbp hap hwp' hwp (by lcv_close) (by lcv_close) ∅)
          (ihc hac hbc hwc hwc' (by lcv_close) (by lcv_close) _)
  case sshrBorrow =>
    intros; rename_i he₀ he₁ hl h _ _ _ _ _ _ _ _
    exact .shrBorrow he₀ he₁ hl h.toShared
  case smutLoan => intros; rename_i he₀ _ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case sshrLoan => intros; rename_i he₀ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case sresBorrow => intros; rename_i he₀ _ _ _ _ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case sresLoan => intros; rename_i he₀ _ _ _ _ _ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case ssymbolicLeft => intros; rename_i he _ _ ha _ _ _ _ _ _; subst he; cases ha
  case sresBorrowLeft => intros; rename_i he _ _ _ ha _ _ _ _ _ _; subst he; cases ha
  case sresBorrowRightF => intros; rename_i he _ _ _ hb _ _ _ _ _; subst he; cases hb
  case sresLoanLeft => intros; rename_i he _ _ _ _ ha _ _ _ _ _ _; subst he; cases ha
  case sresLoanRightF => intros; rename_i he _ _ _ _ _ _ hb _ _ _ _ _; subst he; cases hb
  case sbox =>
    intros; rename_i he₀ he₁ _ ih ha hb hw hw' hca hcb Α
    subst he₀ he₁
    cases ha with
    | box ha =>
      cases hb with
      | box hb =>
        exact .box rfl rfl (ih ha hb (Value.WellFormedL.box_iff.mp hw)
          (Value.WellFormedL.box_iff.mp hw') (by lcv_close) (by lcv_close) Α)
  case stuple =>
    intros; rename_i he₀ he₁ hlen _ ih ha hb hw hw' hca hcb Α
    subst he₀ he₁
    cases ha with
    | tuple ha =>
      cases hb with
      | tuple hb =>
        exact .tuple rfl rfl hlen fun i hi => ih i hi
          (ha _ (List.getElem_mem hi)) (hb _ (List.getElem_mem (by omega)))
          (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
          (Value.WellFormedL.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) Α
  case sbot => intros; rename_i _ he₁ _ _ hb _ _ _ _ _; subst he₁; cases hb
  case smutLoanDeadLeft => intros; rename_i he₀ _ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case sshrLoanLeft => intros; rename_i he₀ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case smutLoanRight => intros; rename_i _ he₁ _ _ _ hb _ _ _ _ _; subst he₁; cases hb
  case sshrLoanRight => intros; rename_i _ he₁ _ _ _ hb _ _ _ _ _; subst he₁; cases hb
  case sadt =>
    intros; rename_i he₀ he₁ hd hlenα hα hlenτ _ ih ha hb hw hw' hca hcb _
    subst he₀ he₁
    cases ha with
    | adt _ _ ha =>
      cases hb with
      | adt _ _ hb =>
        have hwτs := (Value.WellFormedL.adt_iff.mp hw).2
        have hwτs' := (Value.WellFormedL.adt_iff.mp hw').2
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca hcb
        exact .adt rfl rfl hd hlenα hα hlenτ fun j hj => ih j hj
          (ha _ (List.getElem_mem hj)) (hb _ (List.getElem_mem (by omega)))
          (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
          (hca.2 _ (List.getElem_mem hj)) (hcb.2 _ (List.getElem_mem (by omega)))
  case scons =>
    intros; rename_i he₀ he₁ hlenτ hc hlenυ _ ih ha hb hw hw' hca hcb Α
    subst he₀ he₁
    cases ha with
    | cons ha =>
      cases hb with
      | cons hb =>
        exact .cons rfl rfl hlenτ hc hlenυ fun k hk => ih k hk
          (ha _ (List.getElem_mem hk)) (hb _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
          ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) Α
  case sconsAdt =>
    intros; rename_i he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ _ ih ha hb hw hw' hca hcb Α
    subst he₀ he₁ hτf
    cases ha with
    | cons ha =>
      cases hb with
      | adt hd' hcal₀ hb =>
        have hcal := (hd.unique hd') ▸ hcal₀
        have hwadt := hw'.toWF hcb
        have hcb' := hcb
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcb'
        exact .consAdt rfl rfl hd hlenα hlenτ hc hn rfl hlenυ fun k hk => ih k hk
          (ha _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_noLoan hD hd hcal hcb'.2 hb _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_wellFormedL hD hd hw' k (by omega)) (by lcv_close)
          (TypeDecl.fieldTypes_wellFormed hD hd hwadt k (by omega)).closed Α
  case sadtStruct =>
    intros; rename_i he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ _ ih ha hb hw hw' hca hcb Α
    subst he₀ he₁ hτf
    cases ha with
    | adt hd' hcal₀ ha =>
      cases hb with
      | cons hb =>
        have hcal := (hd.unique hd') ▸ hcal₀
        have hwadt := hw.toWF hca
        have hca' := hca
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca'
        exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ fun k hk => ih k hk
          (TypeDecl.fieldTypes_noLoan hD hd hcal hca'.2 ha _ (List.getElem_mem hk))
          (hb _ (List.getElem_mem (by omega)))
          (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
          ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
          (TypeDecl.fieldTypes_wellFormed hD hd hwadt k hk).closed (by lcv_close) Α
  case sadtStructAdt =>
    intro Γ v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hone hlenα hlenα' hlenτ hc _ ih ha hb hw hw'
      hca hcb Α
    subst he₀ he₁
    cases ha with
    | adt hd' hcal₀ ha =>
      cases hb with
      | adt _ _ hb =>
        have hcal := (hd.unique hd') ▸ hcal₀
        have hwadt := hw.toWF hca
        have hwadt' := hw'.toWF hcb
        have hca' := hca
        have hcb' := hcb
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hca' hcb'
        have hu : Subtype D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs)
            (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
          .adtStruct rfl rfl hd hlenα hone rfl (fun _ _ => .refl rfl)
            rfl rfl (fun _ _ => .refl rfl)
        have hn : 0 < T_d.constructors.length := by omega
        have hlenf : (T_d.fieldTypes 0 αs τs).length =
            (T_d.fieldTypes 0 αs' τs').length := by
          simp only [TypeDecl.fieldTypes, List.length_map]
        exact .transRule hu (.consAdt rfl rfl hd hlenα' hlenτ hc hn rfl hlenf fun k hk => ih k hk
          (TypeDecl.fieldTypes_noLoan hD hd hcal hca'.2 ha _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_noLoan hD hd hcal hcb'.2 hb _ (List.getElem_mem _))
          (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
          (TypeDecl.fieldTypes_wellFormedL hD hd hw' k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
          (TypeDecl.fieldTypes_wellFormed hD hd hwadt k hk).closed
          (TypeDecl.fieldTypes_wellFormed hD hd hwadt' k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk)).closed Α)
  case sfnPtr =>
    intro Γ v₀ v₁ n C C' τs τs' τ τ' he₀ he₁ hlen L hc _ _ ihs ihr ha hb hw hw' hca hcb Α
    subst he₀ he₁
    cases ha with
    | fnPtr La hsa hra =>
      cases hb with
      | fnPtr Lb hsb hrb =>
        obtain ⟨βs, hfr⟩ := Fresh.exists (L ∪ La ∪ Lb ∪ Γ.lifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes) n
        have hfr₀ : Fresh n βs (L ∪ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
            (Value.fnPtr n C' τs' τ').allLifetimes) :=
          hfr.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
        have hfra : Fresh n βs (La ∪ (Value.fnPtr n C τs τ).allLifetimes) :=
          hfr.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
        have hfrb : Fresh n βs (Lb ∪ (Value.fnPtr n C' τs' τ').allLifetimes) :=
          hfr.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
        obtain ⟨hC', hC, hsat⟩ := hc βs hfr₀
        obtain ⟨hcs, hct⟩ := Value.fnPtr_openBody_closed hca hfr.1
        obtain ⟨hcs', hct'⟩ := Value.fnPtr_openBody_closed hcb hfr.1
        obtain ⟨-, hws, hwt⟩ := Value.WellFormedL.fnPtr_open hD hw hca (βs.map some)
          (by simp [hfr.1])
        obtain ⟨-, hws', hwt'⟩ := Value.WellFormedL.fnPtr_open hD hw' hcb (βs.map some)
          (by simp [hfr.1])
        exact .fnPtr rfl rfl hlen (hfr₀.mono fun x hx => by
            simp only [Finset.mem_union] at hx ⊢; tauto) hC' rfl hC hsat
          (fun k hk => ihs βs hfr₀ k hk
            (hsb βs hfrb _ (List.getElem_mem _)) (hsa βs hfra _ (List.getElem_mem hk))
            (hws' _ (List.getElem_mem _)) (hws _ (List.getElem_mem hk))
            (hcs' _ (List.getElem_mem _)) (hcs _ (List.getElem_mem hk)) ∅)
          (ihr βs hfr₀ (hra βs hfra) (hrb βs hfrb) hwt hwt' hct hct' ∅)
  case ssymbolicElim => intros; rename_i he₀ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case ssymbolicSubtype => intros; rename_i he₀ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case sifThenElse => intros; rename_i he₀ _ _ _ _ _ ha _ _ _ _ _ _; subst he₀; cases ha
  case scovariant =>
    intros; rename_i ih ha hb hw hw' hca hcb
    exact .covariant (ih ha hb hw hw' hca hcb ∅)
  case scontravariant =>
    intros; rename_i ih ha hb hw hw' hca hcb
    exact .contravariant (ih hb ha hw' hw hcb hca ∅)
  case sinvariant =>
    intros; rename_i ih ih' ha hb hw hw' hca hcb
    exact .invariant (ih ha hb hw hw' hca hcb ∅) (ih' hb ha hw' hw hcb hca ∅)

/-- **Lemma (R)** (blocker B8): between callable (for any liveness predicate
    invariant under renaming) well-formed endpoints, shared subtyping implies regular
    subtyping, at every enclosing-loan index. The callability contexts are
    arbitrary. -/
theorem SharedSubtype.toSubtype_of_callable {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ))
    {Γ Γa Γb : LftCtx} {a b : Value} (h : SharedSubtype D Δ Γ a b)
    (ha : a.CallableAt D Δ (live := live) Γa) (hb : b.CallableAt D Δ (live := live) Γb)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) (Α : LftSet) :
    Subtype D Δ Γ Α a b :=
  SharedDTF.toSubtype_noLoan hD (h.toSharedDTF hD hwa.toL hwa.closed hwb.closed)
    (ha.noLoan hl) (hb.noLoan hl) hwa.toL hwb.toL hwa.closed hwb.closed Α

/-- **Lemma (R)** for the callable well-formed endpoints of `CallWF` (liveness
    `LftLiveNonempty`, as in `Value.Callable`). -/
theorem SharedSubtype.toSubtype_of_callWF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γa Γb : LftCtx} {a b : Value} (h : SharedSubtype D Δ Γ a b)
    (ha : a.CallableAt D Δ (live := LftLiveNonempty) Γa ∧ a.WellFormed D Δ)
    (hb : b.CallableAt D Δ (live := LftLiveNonempty) Γb ∧ b.WellFormed D Δ) (Α : LftSet) :
    Subtype D Δ Γ Α a b :=
  SharedSubtype.toSubtype_of_callable hD (fun ρ Γ α h => by
      rcases α with _ | a
      · exact h.elim
      · exact (LftLive.substLifetimes_iff (ρ := ρ)).mpr h)
    h ha.1 hb.1 ha.2 hb.2 Α



end BorrowCheck.BC

end
