/-
  BorrowCheck.BC.Proofs.DeepTF.SubstEmpty — the polarity-aware `∅ ↦ γ`
  instantiation lemma on deep trans-free derivations.

  Setting: `γ` lies below every lifetime of the *target* side and is not dead
  (`Γ.freshBelow γ`, with the target callable in `Γ`). Between a source whose
  lifetimes are arbitrary (callable when `∅` is considered live) and a callable
  target, every type compared by a `SubtypeDTF`/`SharedDTF` derivation is loan
  free, so `∅` is only ever compared with a target lifetime from below; replacing
  it by `γ` keeps every comparison valid.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Completeness
public import BorrowCheck.BC.Proofs.Callable

@[expose] public section

namespace BorrowCheck.BC

/-- `∅ ↦ γ` on optional lifetimes. -/
abbrev substEmptyOpt (γ : Lifetime) (α : Option Lifetime) : Option Lifetime :=
  some (Lifetime.substEmpty γ α)

private theorem Value.substEmpty_eq (γ : Lifetime) (τ : Value) :
    τ.substEmpty γ = τ.mapOptLifetimes (substEmptyOpt γ) := rfl

/-- At a bound lifetime, instantiation commutes with `∅ ↦ γ`. -/
private theorem TypeDecl.lftArg_substEmpty {T_d : TypeDecl} {αs : List (Option Lifetime)}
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
private theorem Value.substDecl_substEmpty {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} {γ : Lifetime} (hlen : αs.length = T_d.lifetimes.length) :
    ∀ τ : Value, τ.noEmptyLifetime → τ.allLifetimes ⊆ T_d.boundLifetimes →
      (τ.substDecl T_d αs τs).substEmpty γ =
        τ.substDecl T_d (αs.map (substEmptyOpt γ)) (τs.map (Value.substEmpty γ)) := by
  have hopt : ∀ (a : Option Lifetime), a ≠ none → (∀ x ∈ a.toList, x ∈ T_d.boundLifetimes) →
      substEmptyOpt γ (a.bind (T_d.lftArg αs)) =
        a.bind (T_d.lftArg (αs.map (substEmptyOpt γ))) := by
    intro a ha hb
    cases a with
    | none => exact absurd rfl ha
    | some x => exact TypeDecl.lftArg_substEmpty hlen (hb x (by simp))
  have hsub : ∀ {s t : Finset Lifetime}, s ∪ t ⊆ T_d.boundLifetimes →
      s ⊆ T_d.boundLifetimes ∧ t ⊆ T_d.boundLifetimes := fun h =>
    ⟨fun x hx => h (Finset.mem_union_left _ hx), fun x hx => h (Finset.mem_union_right _ hx)⟩
  have hlist : ∀ {ts : List Value} {t : Value}, t ∈ ts →
      ts.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ⊆ T_d.boundLifetimes →
      t.allLifetimes ⊆ T_d.boundLifetimes := fun hm h x hx =>
    h (Values.mem_foldl_allLifetimes hm hx)
  have hoptl : ∀ {a : Option Lifetime}, a.toList.toFinset ⊆ T_d.boundLifetimes →
      ∀ x ∈ a.toList, x ∈ T_d.boundLifetimes := fun h x hx => h (by simpa using hx)
  intro τ
  induction τ using Value.induct with
  | lit | symbolic => intros; simp [Value.substEmpty, Value.mapOptLifetimes, Value.substDecl]
  | var a => intros; simp only [Value.substDecl]; exact TypeDecl.tyArg_substEmpty a
  | tuple ts ih =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left (fun t ht => by
        simpa only [Function.comp_apply, Value.substEmpty_eq] using
          ih t ht (hn t ht) (hlist ht hb))
  | mutBorrow α p c ihp ihc =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbc⟩ := hsub hb
      obtain ⟨hbα, hbp⟩ := hsub hb₁
      have hp := ihp hn.2.1 hbp
      have hc := ihc hn.2.2 hbc
      simp only [Value.substEmpty_eq] at hp hc
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, hp, hc,
        hopt α hn.1 (hoptl hbα)]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbα, hbt⟩ := hsub hb
      have ht := ih hn.2 hbt
      simp only [Value.substEmpty_eq] at ht
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, ht,
        hopt α hn.1 (hoptl hbα)]
  | resBorrow α p β f ihp ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hbα, hbp⟩ := hsub hb₂
      have hp := ihp hn.2.2.1 hbp
      have hf := ihf hn.2.2.2 hbf
      simp only [Value.substEmpty_eq] at hp hf
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, hp, hf,
        hopt α hn.1 (hoptl hbα), hopt β hn.2.1 (hoptl hbβ)]
  | resLoan α p c β f ihp ihc ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hb₃, hbc⟩ := hsub hb₂
      obtain ⟨hbα, hbp⟩ := hsub hb₃
      have hp := ihp hn.2.2.1 hbp
      have hc := ihc hn.2.2.2.1 hbc
      have hf := ihf hn.2.2.2.2 hbf
      simp only [Value.substEmpty_eq] at hp hc hf
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, hp, hc, hf,
        hopt α hn.1 (hoptl hbα), hopt β hn.2.1 (hoptl hbβ)]
  | box t ih | bot t ih =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      have ht := ih hn hb
      simp only [Value.substEmpty_eq] at ht
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, ht]
  | adt U βs ts ih =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbβ, hbt⟩ := hsub hb
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      · refine List.map_congr_left (fun β hβ => ?_)
        refine hopt β (hn.1 β hβ) (fun x hx => hbβ ?_)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨β, hβ, hx⟩
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply, Value.substEmpty_eq] using
            ih t ht (hn.2 t ht) (hlist ht hbt))
  | cons U n ts us iht ihu =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbt, hbu⟩ := hsub hb
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply, Value.substEmpty_eq] using
            iht t ht (hn.1 t ht) (hlist ht hbt))
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply, Value.substEmpty_eq] using
            ihu t ht (hn.2 t ht) (hlist ht hbu))
  | fnPtr ts t ihs ih =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbs, hbt⟩ := hsub hb
      have ht := ih hn.2 hbt
      simp only [Value.substEmpty_eq] at ht
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, List.map_map, ht]
      congr 1
      exact List.map_congr_left (fun t ht => by
        simpa only [Function.comp_apply, Value.substEmpty_eq] using
          ihs t ht (hn.1 t ht) (hlist ht hbs))
  | ifThenElse s t₀ t₁ ih₀ ih₁ =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₀, hb₁⟩ := hsub hb
      have h₀ := ih₀ hn.1 hb₀
      have h₁ := ih₁ hn.2 hb₁
      simp only [Value.substEmpty_eq] at h₀ h₁
      simp only [Value.substEmpty_eq, Value.substDecl, Value.mapOptLifetimes, h₀, h₁]

/-- The fields of a declared ADT, instantiated, commute with `∅ ↦ γ`. -/
private theorem TypeDecl.fieldTypes_substEmpty {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)}
    {τs : List Value} {γ : Lifetime} (hlen : αs.length = T_d.lifetimes.length) :
    (T_d.fieldTypes n αs τs).map (Value.substEmpty γ) =
      T_d.fieldTypes n (αs.map (substEmptyOpt γ)) (τs.map (Value.substEmpty γ)) := by
  obtain ⟨hcons, -⟩ := hD.1 T T_d hT
  have hmem : ∀ τ ∈ (T_d.ctor n).fields, τ.noEmptyLifetime ∧
      τ.allLifetimes ⊆ T_d.boundLifetimes := by
    intro τ hτ
    unfold TypeDecl.ctor at hτ
    cases hc : T_d.constructors[n]? with
    | none => simp [hc] at hτ
    | some C =>
        rw [hc, Option.getD_some] at hτ
        have hC : C ∈ T_d.constructors := List.mem_of_getElem? hc
        exact ⟨hcons.2.1 C hC τ hτ, (hcons.1 C hC τ hτ).1⟩
  simp only [TypeDecl.fieldTypes, List.map_map]
  exact List.map_congr_left (fun τ hτ =>
    Value.substDecl_substEmpty hlen τ (hmem τ hτ).1 (hmem τ hτ).2)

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

/-- Instantiating a callable declared type at callable arguments yields a callable
    type, for any liveness predicate satisfied by the lifetime arguments. -/
private theorem Value.CallableAt.substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hc : T_d.Consistent) {P : Option Lifetime → Prop}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : T_d.typeVars.length = τs.length)
    (hα : ∀ α ∈ αs, P α) (hτ : ∀ τ ∈ τs, τ.CallableAt D Δ P) :
    ∀ t : Value, t.CallableAt D T_d.tyVarCtxAllCallable (LftLiveNonempty (T_d.lftCtx hc)) →
      (t.substDecl T_d αs τs).CallableAt D Δ P := by
  have hlft : ∀ a : Option Lifetime, LftLiveNonempty (T_d.lftCtx hc) a →
      P (a.bind (T_d.lftArg αs)) := by
    intro a ha
    cases a with
    | none => exact ha.elim
    | some x =>
        have hx : x ∈ T_d.boundLifetimes := ha
        have hx' : ∃ b ∈ T_d.lifetimes, b.name = x := by
          simpa [TypeDecl.boundLifetimes] using hx
        obtain ⟨b, hb, hbx⟩ := hx'
        simp only [Option.bind_some, TypeDecl.lftArg]
        cases hfind : T_d.lifetimes.findIdx? (fun b => b.name = x) with
        | none => exact absurd (List.findIdx?_eq_none_iff.mp hfind b hb) (by simp [hbx])
        | some i =>
            have hi : i < αs.length := by
              rw [hlenα]
              exact (List.findIdx?_eq_some_iff_getElem.mp hfind).1
            simp only [List.getElem?_eq_getElem hi, Option.getD_some]
            exact hα _ (List.getElem_mem hi)
  intro t
  induction t using Value.induct with
  | lit => intro _; simp only [Value.substDecl, Value.CallableAt]
  | symbolic | mutLoan | shrLoan | resLoan | resBorrow | bot | ifThenElse =>
      intro h; simp only [Value.CallableAt] at h
  | var a =>
      intro h
      simp only [Value.CallableAt] at h
      obtain ⟨i, hi, rfl⟩ := TypeDecl.tyVarCallable_allCallable h
      obtain ⟨τ, hmem, heq⟩ := TypeDecl.tyArg_of_name (τs := τs) hi hlenτ
      simp only [Value.substDecl, heq]
      exact hτ τ hmem
  | tuple ts ih =>
      intro h
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      rintro _ ⟨t, ht, rfl⟩
      exact ih t ht (h t ht)
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt]
      exact ⟨hlft α h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α t ih =>
      intro h
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt]
      exact ⟨hlft α h.1, ih h.2⟩
  | box t ih =>
      intro h
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt]
      exact ih h
  | adt U βs ts ih =>
      intro h
      simp only [Value.CallableAt] at h
      obtain ⟨U_d, hU, hcal, hβ, hts⟩ := h
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      refine ⟨U_d, hU, hcal, ?_, ?_⟩
      · rintro _ ⟨β, hβm, rfl⟩
        exact hlft β (hβ β hβm)
      · rintro _ ⟨t, ht, rfl⟩
        exact ih t ht (hts t ht)
  | cons U n ts us _ ihu =>
      intro h
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      exact ihu u hu (h u hu)
  | fnPtr ts t ihs ih =>
      intro h
      simp only [Value.CallableAt] at h
      simp only [Value.substDecl, Value.CallableAt, List.mem_map]
      refine ⟨?_, ih h.2⟩
      rintro _ ⟨t', ht', rfl⟩
      exact ihs t' ht' (h.1 t' ht')

/-- The fields of a `has Callable` ADT instantiated at callable arguments are
    callable. -/
private theorem TypeDecl.fieldTypes_callable {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) (hcal : T_d.hasCallable = true)
    {Δ : TyVarCtx} {P : Option Lifetime → Prop} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : T_d.typeVars.length = τs.length)
    (hα : ∀ α ∈ αs, P α) (hτ : ∀ τ ∈ τs, τ.CallableAt D Δ P) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.CallableAt D Δ P := by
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
private theorem Value.substEmpty_lit (l : Literal.Ty) : (Value.lit l).substEmpty γ = .lit l := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
private theorem Value.substEmpty_var (a : String) : (Value.var a).substEmpty γ = .var a := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
private theorem Value.substEmpty_tuple (ts : List Value) :
    (Value.tuple ts).substEmpty γ = .tuple (ts.map (Value.substEmpty γ)) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
  rfl
private theorem Value.substEmpty_mutBorrow (α : Option Lifetime) (p c : Value) :
    (Value.mutBorrow α p c).substEmpty γ =
      .mutBorrow (substEmptyOpt γ α) (p.substEmpty γ) (c.substEmpty γ) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
private theorem Value.substEmpty_shrBorrow (α : Option Lifetime) (t : Value) :
    (Value.shrBorrow α t).substEmpty γ = .shrBorrow (substEmptyOpt γ α) (t.substEmpty γ) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
private theorem Value.substEmpty_box (t : Value) : (Value.box t).substEmpty γ = .box (t.substEmpty γ) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
private theorem Value.substEmpty_adt (T : String) (αs : List (Option Lifetime)) (ts : List Value) :
    (Value.adt T αs ts).substEmpty γ =
      .adt T (αs.map (substEmptyOpt γ)) (ts.map (Value.substEmpty γ)) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
  rfl
private theorem Value.substEmpty_cons (T : String) (n : Nat) (ms us : List Value) :
    (Value.cons T n ms us).substEmpty γ =
      .cons T n (ms.map (Value.substEmpty γ)) (us.map (Value.substEmpty γ)) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
  rfl
private theorem Value.substEmpty_fnPtr (ts : List Value) (t : Value) :
    (Value.fnPtr ts t).substEmpty γ = .fnPtr (ts.map (Value.substEmpty γ)) (t.substEmpty γ) := by
  simp only [Value.substEmpty, Value.mapOptLifetimes]
  rfl
end unfold

/-! ### Lifetimes -/

/-- The setting of the polarity lemma: the lifetimes satisfying `PT` (those of the
    target side) are not dead, and `γ` lies below each of them. -/
structure SubstEmptyCtx (Γ : LftCtx) (γ : Lifetime) (PT : Option Lifetime → Prop) :
    Prop where
  below : ∀ β, PT β → LftLe Γ (some γ) β
  notDead : ∀ β, PT β → ¬ LftDead Γ β

private theorem SubstEmptyCtx.ne_none {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {β : Option Lifetime} (hβ : PT β) : β ≠ none := by
  rintro rfl
  exact hS.notDead none hβ .empty

private theorem substEmptyOpt_some (γ l : Lifetime) : substEmptyOpt γ (some l) = some l := rfl

private theorem substEmptyOpt_of_ne {γ : Lifetime} {α : Option Lifetime} (h : α ≠ none) :
    substEmptyOpt γ α = α := by
  cases α with
  | none => exact absurd rfl h
  | some l => rfl

private theorem SubstEmptyCtx.le_src {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {α β : Option Lifetime} (hβ : PT β) (h : LftLe Γ α β) :
    LftLe Γ (substEmptyOpt γ α) β := by
  cases α with
  | none => exact hS.below β hβ
  | some l => exact h

private theorem SubstEmptyCtx.le_tgt {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {α β : Option Lifetime} (hβ : PT β) (h : LftLe Γ β α) :
    LftLe Γ β (substEmptyOpt γ α) := by
  cases α with
  | none => exact absurd ((LftDead.empty).leDead h) (hS.notDead β hβ)
  | some l => exact h

private theorem SubstEmptyCtx.comp_src {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {q : Variance} {α β : Option Lifetime} (hβ : PT β)
    (h : LftComp Γ q α β) : LftComp Γ q (substEmptyOpt γ α) β := by
  cases q with
  | covariant => exact hS.le_tgt hβ h
  | contravariant => exact hS.le_src hβ h
  | invariant => exact ⟨hS.le_src hβ h.1, hS.le_tgt hβ h.2⟩

private theorem SubstEmptyCtx.comp_tgt {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {q : Variance} {α β : Option Lifetime} (hβ : PT β)
    (h : LftComp Γ q β α) : LftComp Γ q β (substEmptyOpt γ α) := by
  cases q with
  | covariant => exact hS.le_src hβ h
  | contravariant => exact hS.le_tgt hβ h
  | invariant => exact ⟨hS.le_tgt hβ h.1, hS.le_src hβ h.2⟩

private theorem LftSet.filterLe_substEmpty_subset (Γ : LftCtx) (γ : Lifetime) (α : Option Lifetime)
    (Α : LftSet) : LftSet.filterLe Γ α Α ⊆ LftSet.filterLe Γ (substEmptyOpt γ α) Α := by
  cases α with
  | none => intro x hx; simp [LftSet.filterLe] at hx
  | some l => exact Finset.Subset.refl _

/-! ### Layout annotations -/

private theorem Value.compat_substEmpty {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (γ : Lifetime) {τ : Value} (hw : τ.WellFormed D Δ) : Compat D τ (τ.substEmpty γ) :=
  Value.compat_mapOptLifetimes hD _ hw

/-! ### Reflexivity up to layout annotations -/

/-- A type whose lifetimes satisfy `PT` (hence are not `∅`) is equivalent to its
    `∅ ↦ γ` image: they only differ in layout annotations. -/
private theorem Value.substEmpty_equiv {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hPT : ∀ β, PT β → β ≠ none) :
    ∀ x : Value, x.CallableAt D Δ PT → x.WellFormed D Δ →
      (∀ Α, Subtype D Δ Γ Α (x.substEmpty γ) x ∧ Subtype D Δ Γ Α x (x.substEmpty γ)) ∧
      SharedSubtype D Δ Γ (x.substEmpty γ) x ∧ SharedSubtype D Δ Γ x (x.substEmpty γ) := by
  have hV : ∀ {q : Variance} {a b : Value}, Subtype D Δ Γ ∅ a b → Subtype D Δ Γ ∅ b a →
      SubtypeV D Δ Γ q a b := by
    intro q a b h h'
    cases q with
    | covariant => exact .covariant h
    | contravariant => exact .contravariant h'
    | invariant => exact .invariant h h'
  have hVs : ∀ {q : Variance} {a b : Value}, SharedSubtype D Δ Γ a b →
      SharedSubtype D Δ Γ b a → SharedSubtypeV D Δ Γ q a b := by
    intro q a b h h'
    cases q with
    | covariant => exact .covariant h
    | contravariant => exact .contravariant h'
    | invariant => exact .invariant h h'
  intro x
  induction x using Value.induct with
  | lit l =>
      intros
      rw [Value.substEmpty_lit]
      exact ⟨fun _ => ⟨.refl rfl, .refl rfl⟩, .refl rfl, .refl rfl⟩
  | var a =>
      intros
      rw [Value.substEmpty_var]
      exact ⟨fun _ => ⟨.refl rfl, .refl rfl⟩, .refl rfl, .refl rfl⟩
  | symbolic | mutLoan | shrLoan | resLoan | resBorrow | bot | ifThenElse =>
      intro h; simp only [Value.CallableAt] at h
  | tuple ts ih =>
      intro hc hw
      simp only [Value.CallableAt] at hc
      rw [Value.WellFormed.tuple_iff] at hw
      have hi := fun t ht => ih t ht (hc t ht) (hw t ht)
      rw [Value.substEmpty_tuple]
      refine ⟨fun Α => ⟨.tuple rfl rfl (by simp) (fun i hi' => ?_),
        .tuple rfl rfl (by simp) (fun i hi' => ?_)⟩,
        .tuple rfl rfl (by simp) (fun i hi' => ?_), .tuple rfl rfl (by simp) (fun i hi' => ?_)⟩
      · have hi'' : i < ts.length := by simpa using hi'
        simpa only [List.getElem_map] using ((hi _ (List.getElem_mem hi'')).1 Α).1
      · simpa only [List.getElem_map] using ((hi _ (List.getElem_mem hi')).1 Α).2
      · have hi'' : i < ts.length := by simpa using hi'
        simpa only [List.getElem_map] using (hi _ (List.getElem_mem hi'')).2.1
      · simpa only [List.getElem_map] using (hi _ (List.getElem_mem hi')).2.2
  | mutBorrow α p c ihp ihc =>
      intro hc hw
      simp only [Value.CallableAt] at hc
      obtain ⟨-, hwp, hwc⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      have hp := ihp hc.2.1 hwp
      have hcc := ihc hc.2.2 hwc
      rw [Value.substEmpty_mutBorrow, substEmptyOpt_of_ne (hPT α hc.1)]
      exact ⟨fun Α => ⟨.mutBorrow rfl rfl (.refl rfl) (hp.1 ∅).2 (hcc.1 _).1,
        .mutBorrow rfl rfl (.refl rfl) (hp.1 ∅).1 (hcc.1 _).2⟩,
        .mutBorrow rfl rfl (.refl rfl) hp.2.2 hcc.2.1,
        .mutBorrow rfl rfl (.refl rfl) hp.2.1 hcc.2.2⟩
  | shrBorrow α t ih =>
      intro hc hw
      simp only [Value.CallableAt] at hc
      have ht := ih hc.2 (Value.WellFormed.shrBorrow_iff.mp hw)
      rw [Value.substEmpty_shrBorrow, substEmptyOpt_of_ne (hPT α hc.1)]
      exact ⟨fun _ => ⟨.shrBorrow rfl rfl (.refl rfl) ht.2.1,
        .shrBorrow rfl rfl (.refl rfl) ht.2.2⟩,
        .shrBorrow rfl rfl (.refl rfl) ht.2.1, .shrBorrow rfl rfl (.refl rfl) ht.2.2⟩
  | box t ih =>
      intro hc hw
      simp only [Value.CallableAt] at hc
      have ht := ih hc (Value.WellFormed.box_iff.mp hw)
      rw [Value.substEmpty_box]
      exact ⟨fun Α => ⟨.box rfl rfl (ht.1 Α).1, .box rfl rfl (ht.1 Α).2⟩,
        .box rfl rfl ht.2.1, .box rfl rfl ht.2.2⟩
  | adt T αs ts ih =>
      intro hc hw
      simp only [Value.CallableAt] at hc
      obtain ⟨T_d, hT, -, hα, hts⟩ := hc
      have hargs := (Value.WellFormed.adt_iff.mp hw).2
      have hi := fun t ht => ih t ht (hts t ht) (hargs t ht)
      have hαs : αs.map (substEmptyOpt γ) = αs := by
        conv_rhs => rw [← List.map_id αs]
        exact List.map_congr_left (fun α hm => substEmptyOpt_of_ne (hPT α (hα α hm)))
      rw [Value.substEmpty_adt, hαs]
      have hl : ∀ i (hi : i < αs.length) (q : Variance), LftComp Γ q αs[i] αs[i] :=
        fun i _ q => LftComp.refl' Γ q _
      refine ⟨fun Α => ⟨.adt rfl rfl hT rfl (fun i hi => hl i hi _) (by simp)
          (fun j hj => ?_),
        .adt rfl rfl hT rfl (fun i hi => hl i hi _) (by simp) (fun j hj => ?_)⟩,
        .adt rfl rfl hT rfl (fun i hi => hl i hi _) (by simp) (fun j hj => ?_),
        .adt rfl rfl hT rfl (fun i hi => hl i hi _) (by simp) (fun j hj => ?_)⟩
      · have hj' : j < ts.length := by simpa using hj
        have h := hi _ (List.getElem_mem hj')
        simpa only [List.getElem_map] using hV (h.1 ∅).1 (h.1 ∅).2
      · have h := hi _ (List.getElem_mem hj)
        simpa only [List.getElem_map] using hV (h.1 ∅).2 (h.1 ∅).1
      · have hj' : j < ts.length := by simpa using hj
        have h := hi _ (List.getElem_mem hj')
        simpa only [List.getElem_map] using hVs h.2.1 h.2.2
      · have h := hi _ (List.getElem_mem hj)
        simpa only [List.getElem_map] using hVs h.2.2 h.2.1
  | cons T n ms us _ ihu =>
      intro hc hw
      simp only [Value.CallableAt] at hc
      obtain ⟨hwm, -, hwu⟩ := Value.WellFormed.cons_iff.mp hw
      have hi := fun u hu => ihu u hu (hc u hu) (hwu u hu)
      have hm : ∀ j (hj : j < ms.length),
          Compat D (ms[j]) ((ms.map (Value.substEmpty γ))[j]'(by simpa using hj)) := by
        intro j hj
        simpa only [List.getElem_map] using Value.compat_substEmpty hD γ (hwm _ (List.getElem_mem hj))
      have hm' : ∀ j (hj : j < (ms.map (Value.substEmpty γ)).length),
          Compat D (ms.map (Value.substEmpty γ))[j] (ms[j]'(by simpa using hj)) := by
        intro j hj
        exact (hm j (by simpa using hj)).symm
      rw [Value.substEmpty_cons]
      refine ⟨fun Α => ⟨.cons rfl rfl (by simp) hm' (by simp) (fun k hk => ?_),
        .cons rfl rfl (by simp) hm (by simp) (fun k hk => ?_)⟩,
        .cons rfl rfl (by simp) hm' (by simp) (fun k hk => ?_),
        .cons rfl rfl (by simp) hm (by simp) (fun k hk => ?_)⟩
      · have hk' : k < us.length := by simpa using hk
        simpa only [List.getElem_map] using ((hi _ (List.getElem_mem hk')).1 Α).1
      · simpa only [List.getElem_map] using ((hi _ (List.getElem_mem hk)).1 Α).2
      · have hk' : k < us.length := by simpa using hk
        simpa only [List.getElem_map] using (hi _ (List.getElem_mem hk')).2.1
      · simpa only [List.getElem_map] using (hi _ (List.getElem_mem hk)).2.2
  | fnPtr ts t ihs ih =>
      intro hc hw
      simp only [Value.CallableAt] at hc
      obtain ⟨hws, hwt⟩ := Value.WellFormed.fnPtr_iff.mp hw
      have hi := fun u hu => ihs u hu (hc.1 u hu) (hws u hu)
      have ht := ih hc.2 hwt
      rw [Value.substEmpty_fnPtr]
      refine ⟨fun _ => ⟨.fnPtr rfl rfl (by simp) (fun k hk => ?_) (ht.1 ∅).1,
        .fnPtr rfl rfl (by simp) (fun k hk => ?_) (ht.1 ∅).2⟩,
        .fnPtr rfl rfl (by simp) (fun k hk => ?_) ht.2.1,
        .fnPtr rfl rfl (by simp) (fun k hk => ?_) ht.2.2⟩
      · have hk' : k < ts.length := by simpa using hk
        simpa only [List.getElem_map] using ((hi _ (List.getElem_mem hk')).1 ∅).2
      · simpa only [List.getElem_map] using ((hi _ (List.getElem_mem hk)).1 ∅).1
      · have hk' : k < ts.length := by simpa using hk
        simpa only [List.getElem_map] using (hi _ (List.getElem_mem hk')).2.2
      · simpa only [List.getElem_map] using (hi _ (List.getElem_mem hk)).2.1

/-! ### Callable and well-formed endpoints -/

/-- Callable (with liveness predicate `P`) and well formed. -/
abbrev CallWF (D : DeclCtx) (Δ : TyVarCtx) (P : Option Lifetime → Prop) (x : Value) : Prop :=
  x.CallableAt D Δ P ∧ x.WellFormed D Δ

section CallWF
variable {D : DeclCtx} {Δ : TyVarCtx} {P : Option Lifetime → Prop}

private theorem CallWF.mutBorrow {α : Option Lifetime} {p c : Value}
    (h : CallWF D Δ P (.mutBorrow α p c)) : P α ∧ CallWF D Δ P p ∧ CallWF D Δ P c := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨-, hwp, hwc⟩ := Value.WellFormed.mutBorrow_iff.mp hw
  exact ⟨hc.1, ⟨hc.2.1, hwp⟩, ⟨hc.2.2, hwc⟩⟩

private theorem CallWF.shrBorrow {α : Option Lifetime} {t : Value}
    (h : CallWF D Δ P (.shrBorrow α t)) : P α ∧ CallWF D Δ P t := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  exact ⟨hc.1, hc.2, Value.WellFormed.shrBorrow_iff.mp hw⟩

private theorem CallWF.box {t : Value} (h : CallWF D Δ P (.box t)) : CallWF D Δ P t := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  exact ⟨hc, Value.WellFormed.box_iff.mp hw⟩

private theorem CallWF.tuple {ts : List Value} (h : CallWF D Δ P (.tuple ts)) :
    ∀ t ∈ ts, CallWF D Δ P t := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  exact fun t ht => ⟨hc t ht, Value.WellFormed.tuple_iff.mp hw t ht⟩

private theorem CallWF.fnPtr {ts : List Value} {t : Value} (h : CallWF D Δ P (.fnPtr ts t)) :
    (∀ t' ∈ ts, CallWF D Δ P t') ∧ CallWF D Δ P t := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨hws, hwt⟩ := Value.WellFormed.fnPtr_iff.mp hw
  exact ⟨fun t' ht' => ⟨hc.1 t' ht', hws t' ht'⟩, hc.2, hwt⟩

private theorem CallWF.cons {T : String} {n : Nat} {ms us : List Value}
    (h : CallWF D Δ P (.cons T n ms us)) :
    (∀ u ∈ us, CallWF D Δ P u) ∧ (∀ m ∈ ms, m.WellFormed D Δ) := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨hwm, -, hwu⟩ := Value.WellFormed.cons_iff.mp hw
  exact ⟨fun u hu => ⟨hc u hu, hwu u hu⟩, hwm⟩

private theorem CallWF.adt {T : String} {αs : List (Option Lifetime)} {ts : List Value}
    (h : CallWF D Δ P (.adt T αs ts)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.hasCallable = true ∧ (∀ α ∈ αs, P α) ∧
      (∀ t ∈ ts, CallWF D Δ P t) ∧ T_d.lifetimes.length = αs.length ∧
      T_d.typeVars.length = ts.length := by
  obtain ⟨hc, hw⟩ := h
  simp only [Value.CallableAt] at hc
  obtain ⟨T_d, hT, hcal, hα, hts⟩ := hc
  obtain ⟨⟨T_d', hT', hlα, hlτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
  cases hT.unique hT'
  exact ⟨T_d, hT, hcal, hα, fun t ht => ⟨hts t ht, hargs t ht⟩, hlα, hlτ⟩

theorem CallWF.fields (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {ts : List Value} (hT : D.HasTypeDecl T T_d)
    (h : CallWF D Δ P (.adt T αs ts)) :
    ∀ k (hk : k < (T_d.fieldTypes n αs ts).length), CallWF D Δ P (T_d.fieldTypes n αs ts)[k] := by
  obtain ⟨T_d', hT', hcal, hα, hts, hlα, hlτ⟩ := h.adt
  cases hT.unique hT'
  intro k hk
  exact ⟨TypeDecl.fieldTypes_callable hD hT hcal hlα.symm hlτ hα (fun t ht => (hts t ht).1) _
    (List.getElem_mem hk), TypeDecl.fieldTypes_wellFormed hD hT h.2 k hk⟩

private theorem CallWF.not_mutLoan {α : Option Lifetime} {t : Value} :
    ¬ CallWF D Δ P (.mutLoan α t) := fun ⟨hc, _⟩ => by simp only [Value.CallableAt] at hc
private theorem CallWF.not_shrLoan {α : Option Lifetime} {t : Value} :
    ¬ CallWF D Δ P (.shrLoan α t) := fun ⟨hc, _⟩ => by simp only [Value.CallableAt] at hc
private theorem CallWF.not_resBorrow {α β : Option Lifetime} {p f : Value} :
    ¬ CallWF D Δ P (.resBorrow α p β f) := fun ⟨hc, _⟩ => by
  simp only [Value.CallableAt] at hc
private theorem CallWF.not_resLoan {α β : Option Lifetime} {p c f : Value} :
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

/-- `Compat` between a source layout annotation and the `∅ ↦ γ` image of a
    well-formed one. -/
private theorem Compat.substEmpty_left {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {γ : Lifetime} {a b : Value} (hw : a.WellFormed D Δ) (h : Compat D a b) :
    Compat D (a.substEmpty γ) b :=
  (Value.compat_substEmpty hD (Δ := Δ) γ hw).symm.trans h

private theorem Compat.substEmpty_right {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {γ : Lifetime} {a b : Value} (hw : b.WellFormed D Δ) (h : Compat D a b) :
    Compat D a (b.substEmpty γ) :=
  h.trans (Value.compat_substEmpty hD (Δ := Δ) γ hw)

/-- The instantiated signature of a well-formed function commutes with `∅ ↦ γ`. -/
theorem FunDecl.sig_substEmpty {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {αs : List (Option Lifetime)}
    {τs : List Value} {γ : Lifetime} (hlen : αs.length = f_d.lifetimes.length) :
    (f_d.sig αs τs).type.substEmpty γ =
      (f_d.sig (αs.map (substEmptyOpt γ)) (τs.map (Value.substEmpty γ))).type := by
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
  simp only [FunDecl.sig, Value.substEmpty_fnPtr, List.map_map]
  congr 1
  · refine List.map_congr_left (fun p hp => ?_)
    exact hsig p.2 (List.mem_append_left _ (List.mem_map_of_mem hp))
  · exact hsig _ (List.mem_append_right _ (List.mem_singleton_self _))

/-! ### Folded structure comparison in the core judgements -/

/-- The proof-only `adtStructAdt` comparison is derivable in core subtyping (an
    unfold/refold round trip). -/
private theorem Subtype.adtStructAdt_core {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)}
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
    {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)}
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

/-! ### The polarity lemma -/

/-- Shorthand: the relation proved by the polarity lemma for a judgement `R`
    relating `a` to `b`: if `a` is the source and `b` the target, `a[∅ ↦ γ]` is
    related to `b`; if `a` is the target and `b` the source, `a` is related to
    `b[∅ ↦ γ]`. -/
abbrev SubstEmptyPol (D : DeclCtx) (Δ : TyVarCtx) (γ : Lifetime)
    (PT : Option Lifetime → Prop) (R : Value → Value → Prop) (a b : Value) : Prop :=
  (CallWF D Δ (fun _ => True) a → CallWF D Δ PT b → R (a.substEmpty γ) b) ∧
  (CallWF D Δ PT a → CallWF D Δ (fun _ => True) b → R a (b.substEmpty γ))

mutual

/-- **Polarity lemma** for deep trans-free regular subtyping. -/
theorem SubtypeDTF.substEmpty {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {Α : LftSet} {a b : Value} :
    SubtypeDTF D Δ Γ Α a b → SubstEmptyPol D Δ γ PT (Subtype D Δ Γ Α) a b
  | .refl he => by
      subst he
      have hne : ∀ β, PT β → β ≠ none := fun _ hβ => hS.ne_none hβ
      exact ⟨fun _ ht => ((Value.substEmpty_equiv hD (Γ := Γ) (γ := γ) hne _ ht.1 ht.2).1 Α).1,
        fun ht _ => ((Value.substEmpty_equiv hD (Γ := Γ) (γ := γ) hne _ ht.1 ht.2).1 Α).2⟩
  | .literalValue he₀ he₁ => by
      subst he₀ he₁
      exact ⟨fun _ _ => by rw [Value.substEmpty_lit]; exact .literalValue rfl rfl,
        fun _ _ => by
          rw [Literal.Val.toType, Value.substEmpty_lit]; exact .literalValue rfl rfl⟩
  | .symbolicElim he₀ _ | .symbolicSubtype he₀ _ _ | .symbolicLeft he₀ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_symbolic, fun ht _ => absurd ht CallWF.not_symbolic⟩
  | .ifThenElse he₀ _ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_ifThenElse,
        fun ht _ => absurd ht CallWF.not_ifThenElse⟩
  | .mutLoan he₀ _ _ _ | .mutLoanDeadLeft he₀ _ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_mutLoan, fun ht _ => absurd ht CallWF.not_mutLoan⟩
  | .shrLoan he₀ _ _ _ | .shrLoanSubsumed he₀ _ _ _ _ | .shrLoanDeadLeft he₀ _ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_shrLoan, fun ht _ => absurd ht CallWF.not_shrLoan⟩
  | .resLoan he₀ _ _ _ _ _ _ | .resLoanLeft he₀ _ _ _ _ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_resLoan, fun ht _ => absurd ht CallWF.not_resLoan⟩
  | .resBorrow he₀ _ _ _ _ _ | .resBorrowLeft he₀ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_resBorrow,
        fun ht _ => absurd ht CallWF.not_resBorrow⟩
  | .resLoanRight he₁ _ _ _ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_resLoan, fun _ hs => absurd hs CallWF.not_resLoan⟩
  | .resBorrowRight he₁ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_resBorrow,
        fun _ hs => absurd hs CallWF.not_resBorrow⟩
  | .bot _ he₁ _ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_bot, fun _ hs => absurd hs CallWF.not_bot⟩
  | .mutLoanRight _ he₁ _ _ | .mutLoanSame _ he₁ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_mutLoan, fun _ hs => absurd hs CallWF.not_mutLoan⟩
  | .shrLoanRight _ he₁ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_shrLoan, fun _ hs => absurd hs CallWF.not_shrLoan⟩
  | .mutBorrow he₀ he₁ hl hp hc => by
      subst he₀ he₁
      have ihp := SubtypeDTF.substEmpty hD hS hp
      have ihc := SubtypeDTF.substEmpty hD hS hc
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨-, hsp, hsc⟩ := hs.mutBorrow
        obtain ⟨hβ, htp, htc⟩ := ht.mutBorrow
        rw [Value.substEmpty_mutBorrow]
        exact .mutBorrow rfl rfl (hS.le_tgt hβ hl) (ihp.2 htp hsp)
          ((ihc.1 hsc htc).mono_alpha (LftSet.filterLe_substEmpty_subset _ _ _ _))
      · obtain ⟨hα, htp, htc⟩ := ht.mutBorrow
        obtain ⟨-, hsp, hsc⟩ := hs.mutBorrow
        rw [Value.substEmpty_mutBorrow]
        exact .mutBorrow rfl rfl (hS.le_src hα hl) (ihp.1 hsp htp) (ihc.2 htc hsc)
  | .shrBorrow he₀ he₁ hl h => by
      subst he₀ he₁
      have ih := SharedDTF.substEmpty hD hS h
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨-, hs'⟩ := hs.shrBorrow
        obtain ⟨hβ, ht'⟩ := ht.shrBorrow
        rw [Value.substEmpty_shrBorrow]
        exact .shrBorrow rfl rfl (hS.le_tgt hβ hl) (ih.1 hs' ht')
      · obtain ⟨hα, ht'⟩ := ht.shrBorrow
        obtain ⟨-, hs'⟩ := hs.shrBorrow
        rw [Value.substEmpty_shrBorrow]
        exact .shrBorrow rfl rfl (hS.le_src hα hl) (ih.2 ht' hs')
  | .box he₀ he₁ h => by
      subst he₀ he₁
      have ih := SubtypeDTF.substEmpty hD hS h
      exact ⟨fun hs ht => by rw [Value.substEmpty_box]; exact .box rfl rfl (ih.1 hs.box ht.box),
        fun ht hs => by rw [Value.substEmpty_box]; exact .box rfl rfl (ih.2 ht.box hs.box)⟩
  | .tuple (τs := τs) (τs' := τs') he₀ he₁ hlen h => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · rw [Value.substEmpty_tuple]
        refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
        have hi' : i < τs.length := by simpa using hi
        simpa only [List.getElem_map] using
          (SubtypeDTF.substEmpty hD hS (h i hi')).1 (hs.tuple _ (List.getElem_mem hi'))
            (ht.tuple _ (List.getElem_mem (hlen ▸ hi')))
      · rw [Value.substEmpty_tuple]
        refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
        simpa only [List.getElem_map] using
          (SubtypeDTF.substEmpty hD hS (h i hi)).2 (ht.tuple _ (List.getElem_mem hi))
            (hs.tuple _ (List.getElem_mem (hlen ▸ hi)))
  | .adt (αs := αs) (αs' := αs') (τs := τs) (τs' := τs') he₀ he₁ hd hlenα hα hlenτ h => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        obtain ⟨-, -, -, htα, htτ, -, -⟩ := ht.adt
        rw [Value.substEmpty_adt]
        refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
          (fun j hj => ?_)
        · have hi' : i < αs.length := by simpa using hi
          simpa only [List.getElem_map] using
            hS.comp_src (htα _ (List.getElem_mem (hlenα ▸ hi'))) (hα i hi')
        · have hj' : j < τs.length := by simpa using hj
          simpa only [List.getElem_map] using
            (SubtypeVDTF.substEmpty hD hS (h j hj')).1 (hsτ _ (List.getElem_mem hj'))
              (htτ _ (List.getElem_mem (hlenτ ▸ hj')))
      · obtain ⟨-, -, -, htα, htτ, -, -⟩ := ht.adt
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        rw [Value.substEmpty_adt]
        refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
          (fun j hj => ?_)
        · simpa only [List.getElem_map] using
            hS.comp_tgt (htα _ (List.getElem_mem hi)) (hα i hi)
        · simpa only [List.getElem_map] using
            (SubtypeVDTF.substEmpty hD hS (h j hj)).2 (htτ _ (List.getElem_mem hj))
              (hsτ _ (List.getElem_mem (hlenτ ▸ hj)))
  | .cons (τs := ms) (τs' := ms') (υs := υs) (υs' := υs') he₀ he₁ hlenτ hc hlenυ h => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨hsυ, hsm⟩ := hs.cons
        obtain ⟨htυ, -⟩ := ht.cons
        rw [Value.substEmpty_cons]
        refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
          (fun k hk => ?_)
        · have hj' : j < ms.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsm _ (List.getElem_mem hj')) (hc j hj')
        · have hk' : k < υs.length := by simpa using hk
          simpa only [List.getElem_map] using
            (SubtypeDTF.substEmpty hD hS (h k hk')).1 (hsυ _ (List.getElem_mem hk'))
              (htυ _ (List.getElem_mem (hlenυ ▸ hk')))
      · obtain ⟨htυ, -⟩ := ht.cons
        obtain ⟨hsυ, hsm⟩ := hs.cons
        rw [Value.substEmpty_cons]
        refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
          (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsm _ (List.getElem_mem (hlenτ ▸ hj))) (hc j hj)
        · simpa only [List.getElem_map] using
            (SubtypeDTF.substEmpty hD hS (h k hk)).2 (htυ _ (List.getElem_mem hk))
              (hsυ _ (List.getElem_mem (hlenυ ▸ hk)))
  | .consAdt (T_d := T_d) (n := n) (αs' := αs') (τs := ms) (τs' := τs') (υs := υs)
      he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h => by
      have ih := fun k hk => SubtypeDTF.substEmpty hD hS (h k hk)
      subst he₀ he₁ hτf
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨hsυ, hsm⟩ := hs.cons
        have htf := CallWF.fields hD (n := n) hd ht
        rw [Value.substEmpty_cons]
        refine .consAdt rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => ?_) hn rfl
          (by simpa using hlenυ) (fun k hk => ?_)
        · have hj' : j < ms.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsm _ (List.getElem_mem hj')) (hc j hj')
        · have hk' : k < υs.length := by simpa using hk
          simpa only [List.getElem_map] using
            (ih k hk').1 (hsυ _ (List.getElem_mem hk'))
              (htf k (hlenυ ▸ hk'))
      · obtain ⟨htυ, -⟩ := ht.cons
        have hsf := CallWF.fields hD (n := n) hd hs
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := n) (τs := τs') (γ := γ)
          hlenα
        rw [Value.substEmpty_adt]
        refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
          (fun j hj => ?_) hn rfl (by simpa [← hcomm] using hlenυ) (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsτ _ (List.getElem_mem (hlenτ ▸ hj))).2 (hc j hj)
        · simp only [← hcomm, List.getElem_map]
          exact (ih k hk).2 (htυ _ (List.getElem_mem hk))
            (hsf k (hlenυ ▸ hk))
  | .adtStruct (T_d := T_d) (αs := αs) (τs := τs) (τs' := ms) (υs := υs)
      he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h => by
      have ih := fun k hk => SubtypeDTF.substEmpty hD hS (h k hk)
      subst he₀ he₁ hτf
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨htυ, -⟩ := ht.cons
        have hsf := CallWF.fields hD (n := 0) hd hs
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := 0) (τs := τs) (γ := γ)
          hlenα
        rw [Value.substEmpty_adt]
        refine .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
          (fun j hj => ?_) rfl (by simpa [← hcomm] using hlenυ) (fun k hk => ?_)
        · have hj' : j < τs.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsτ _ (List.getElem_mem hj')).2 (hc j hj')
        · have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [← hcomm] using hk
          simp only [← hcomm, List.getElem_map]
          exact (ih k hk').1 (hsf k hk')
            (htυ _ (List.getElem_mem (hlenυ ▸ hk')))
      · obtain ⟨hsυ, hsm⟩ := hs.cons
        have htf := CallWF.fields hD (n := 0) hd ht
        rw [Value.substEmpty_cons]
        refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlenτ) (fun j hj => ?_) rfl
          (by simpa using hlenυ) (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsm _ (List.getElem_mem (hlenτ ▸ hj))) (hc j hj)
        · simpa only [List.getElem_map] using
            (ih k hk).2 (htf k hk)
              (hsυ _ (List.getElem_mem (hlenυ ▸ hk)))
  | .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc h => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · have hsf := CallWF.fields hD (n := 0) hd hs
        have htf := CallWF.fields hD (n := 0) hd ht
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := 0) (τs := τs) (γ := γ)
          hlenα
        rw [Value.substEmpty_adt]
        refine Subtype.adtStructAdt_core rfl rfl hd hone (by simpa using hlenα) hlenα'
          (by simpa using hlenτ) (fun j hj => ?_) (fun k hk => ?_)
        · have hj' : j < τs.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsτ _ (List.getElem_mem hj')).2 (hc j hj')
        · have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [← hcomm] using hk
          simp only [← hcomm, List.getElem_map]
          exact (SubtypeDTF.substEmpty hD hS (h k hk')).1 (hsf k hk') (htf k _)
      · have hsf := CallWF.fields hD (n := 0) hd hs
        have htf := CallWF.fields hD (n := 0) hd ht
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := 0) (τs := τs') (γ := γ)
          hlenα'
        rw [Value.substEmpty_adt]
        refine Subtype.adtStructAdt_core rfl rfl hd hone hlenα (by simpa using hlenα')
          (by simpa using hlenτ) (fun j hj => ?_) (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsτ _ (List.getElem_mem (hlenτ ▸ hj))).2 (hc j hj)
        · simp only [← hcomm, List.getElem_map]
          exact (SubtypeDTF.substEmpty hD hS (h k hk)).2 (htf k hk) (hsf k _)
  | .fnPtr (τs := τs) (τs' := τs') he₀ he₁ hlen hs' h => by
      subst he₀ he₁
      have ih := SubtypeDTF.substEmpty hD hS h
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨hsi, hso⟩ := hs.fnPtr
        obtain ⟨hti, hto⟩ := ht.fnPtr
        rw [Value.substEmpty_fnPtr]
        refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih.1 hso hto)
        have hk' : k < τs.length := by simpa using hk
        simpa only [List.getElem_map] using
          (SubtypeDTF.substEmpty hD hS (hs' k hk')).2 (hti _ (List.getElem_mem (hlen ▸ hk')))
            (hsi _ (List.getElem_mem hk'))
      · obtain ⟨hti, hto⟩ := ht.fnPtr
        obtain ⟨hsi, hso⟩ := hs.fnPtr
        rw [Value.substEmpty_fnPtr]
        refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih.2 hto hso)
        simpa only [List.getElem_map] using
          (SubtypeDTF.substEmpty hD hS (hs' k hk)).1 (hsi _ (List.getElem_mem (hlen ▸ hk)))
            (hti _ (List.getElem_mem hk))

/-- **Polarity lemma**, variance-indexed. -/
private theorem SubtypeVDTF.substEmpty {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {q : Variance} {a b : Value} :
    SubtypeVDTF D Δ Γ q a b → SubstEmptyPol D Δ γ PT (SubtypeV D Δ Γ q) a b
  | .covariant h =>
      ⟨fun hs ht => .covariant ((SubtypeDTF.substEmpty hD hS h).1 hs ht),
        fun ht hs => .covariant ((SubtypeDTF.substEmpty hD hS h).2 ht hs)⟩
  | .contravariant h =>
      ⟨fun hs ht => .contravariant ((SubtypeDTF.substEmpty hD hS h).2 ht hs),
        fun ht hs => .contravariant ((SubtypeDTF.substEmpty hD hS h).1 hs ht)⟩
  | .invariant h h' =>
      ⟨fun hs ht => .invariant ((SubtypeDTF.substEmpty hD hS h).1 hs ht)
          ((SubtypeDTF.substEmpty hD hS h').2 ht hs),
        fun ht hs => .invariant ((SubtypeDTF.substEmpty hD hS h).2 ht hs)
          ((SubtypeDTF.substEmpty hD hS h').1 hs ht)⟩

/-- **Polarity lemma** for deep trans-free shared subtyping. -/
private theorem SharedDTF.substEmpty {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {a b : Value} :
    SharedDTF D Δ Γ a b → SubstEmptyPol D Δ γ PT (SharedSubtype D Δ Γ) a b
  | .refl he => by
      subst he
      have hne : ∀ β, PT β → β ≠ none := fun _ hβ => hS.ne_none hβ
      exact ⟨fun _ ht => (Value.substEmpty_equiv hD (Γ := Γ) (γ := γ) hne _ ht.1 ht.2).2.1,
        fun ht _ => (Value.substEmpty_equiv hD (Γ := Γ) (γ := γ) hne _ ht.1 ht.2).2.2⟩
  | .literalValue he₀ he₁ => by
      subst he₀ he₁
      exact ⟨fun _ _ => by rw [Value.substEmpty_lit]; exact .literalValue rfl rfl,
        fun _ _ => by
          rw [Literal.Val.toType, Value.substEmpty_lit]; exact .literalValue rfl rfl⟩
  | .symbolicElim he₀ _ | .symbolicSubtype he₀ _ _ | .symbolicLeft he₀ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_symbolic, fun ht _ => absurd ht CallWF.not_symbolic⟩
  | .ifThenElse he₀ _ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_ifThenElse,
        fun ht _ => absurd ht CallWF.not_ifThenElse⟩
  | .mutLoan he₀ _ _ _ | .mutLoanDeadLeft he₀ _ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_mutLoan, fun ht _ => absurd ht CallWF.not_mutLoan⟩
  | .shrLoan he₀ _ _ | .shrLoanLeft he₀ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_shrLoan, fun ht _ => absurd ht CallWF.not_shrLoan⟩
  | .resLoan he₀ _ _ _ _ _ _ | .resLoanLeft he₀ _ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_resLoan, fun ht _ => absurd ht CallWF.not_resLoan⟩
  | .resBorrow he₀ _ _ _ _ _ | .resBorrowLeft he₀ _ _ => by
      subst he₀
      exact ⟨fun hs _ => absurd hs CallWF.not_resBorrow,
        fun ht _ => absurd ht CallWF.not_resBorrow⟩
  | .resBorrowRightF he₁ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_resBorrow,
        fun _ hs => absurd hs CallWF.not_resBorrow⟩
  | .resLoanRightF he₁ _ _ _ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_resLoan, fun _ hs => absurd hs CallWF.not_resLoan⟩
  | .bot _ he₁ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_bot, fun _ hs => absurd hs CallWF.not_bot⟩
  | .mutLoanRight _ he₁ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_mutLoan, fun _ hs => absurd hs CallWF.not_mutLoan⟩
  | .shrLoanRight _ he₁ _ => by
      subst he₁
      exact ⟨fun _ ht => absurd ht CallWF.not_shrLoan, fun _ hs => absurd hs CallWF.not_shrLoan⟩
  | .mutBorrow he₀ he₁ hl hp hc => by
      subst he₀ he₁
      have ihp := SharedDTF.substEmpty hD hS hp
      have ihc := SharedDTF.substEmpty hD hS hc
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨-, hsp, hsc⟩ := hs.mutBorrow
        obtain ⟨hβ, htp, htc⟩ := ht.mutBorrow
        rw [Value.substEmpty_mutBorrow]
        exact .mutBorrow rfl rfl (hS.le_tgt hβ hl) (ihp.2 htp hsp) (ihc.1 hsc htc)
      · obtain ⟨hα, htp, htc⟩ := ht.mutBorrow
        obtain ⟨-, hsp, hsc⟩ := hs.mutBorrow
        rw [Value.substEmpty_mutBorrow]
        exact .mutBorrow rfl rfl (hS.le_src hα hl) (ihp.1 hsp htp) (ihc.2 htc hsc)
  | .shrBorrow he₀ he₁ hl h => by
      subst he₀ he₁
      have ih := SharedDTF.substEmpty hD hS h
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨-, hs'⟩ := hs.shrBorrow
        obtain ⟨hβ, ht'⟩ := ht.shrBorrow
        rw [Value.substEmpty_shrBorrow]
        exact .shrBorrow rfl rfl (hS.le_tgt hβ hl) (ih.1 hs' ht')
      · obtain ⟨hα, ht'⟩ := ht.shrBorrow
        obtain ⟨-, hs'⟩ := hs.shrBorrow
        rw [Value.substEmpty_shrBorrow]
        exact .shrBorrow rfl rfl (hS.le_src hα hl) (ih.2 ht' hs')
  | .box he₀ he₁ h => by
      subst he₀ he₁
      have ih := SharedDTF.substEmpty hD hS h
      exact ⟨fun hs ht => by rw [Value.substEmpty_box]; exact .box rfl rfl (ih.1 hs.box ht.box),
        fun ht hs => by rw [Value.substEmpty_box]; exact .box rfl rfl (ih.2 ht.box hs.box)⟩
  | .tuple (τs := τs) (τs' := τs') he₀ he₁ hlen h => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · rw [Value.substEmpty_tuple]
        refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
        have hi' : i < τs.length := by simpa using hi
        simpa only [List.getElem_map] using
          (SharedDTF.substEmpty hD hS (h i hi')).1 (hs.tuple _ (List.getElem_mem hi'))
            (ht.tuple _ (List.getElem_mem (hlen ▸ hi')))
      · rw [Value.substEmpty_tuple]
        refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
        simpa only [List.getElem_map] using
          (SharedDTF.substEmpty hD hS (h i hi)).2 (ht.tuple _ (List.getElem_mem hi))
            (hs.tuple _ (List.getElem_mem (hlen ▸ hi)))
  | .adt (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hlenα hα hlenτ hsh => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        obtain ⟨-, -, -, htα, htτ, -, -⟩ := ht.adt
        rw [Value.substEmpty_adt]
        refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
          (fun j hj => ?_)
        · have hi' : i < αs.length := by simpa using hi
          simpa only [List.getElem_map] using
            hS.comp_src (htα _ (List.getElem_mem (hlenα ▸ hi'))) (hα i hi')
        · have hj' : j < τs.length := by simpa using hj
          simpa only [List.getElem_map] using
            (SharedVDTF.substEmpty hD hS (hsh j hj')).1 (hsτ _ (List.getElem_mem hj'))
              (htτ _ (List.getElem_mem (hlenτ ▸ hj')))
      · obtain ⟨-, -, -, htα, htτ, -, -⟩ := ht.adt
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        rw [Value.substEmpty_adt]
        refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
          (fun j hj => ?_)
        · simpa only [List.getElem_map] using
            hS.comp_tgt (htα _ (List.getElem_mem hi)) (hα i hi)
        · simpa only [List.getElem_map] using
            (SharedVDTF.substEmpty hD hS (hsh j hj)).2 (htτ _ (List.getElem_mem hj))
              (hsτ _ (List.getElem_mem (hlenτ ▸ hj)))
  | .cons (τs := ms) (τs' := ms') (υs := υs) (υs' := υs') he₀ he₁ hlenτ hc hlenυ h => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨hsυ, hsm⟩ := hs.cons
        obtain ⟨htυ, -⟩ := ht.cons
        rw [Value.substEmpty_cons]
        refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
          (fun k hk => ?_)
        · have hj' : j < ms.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsm _ (List.getElem_mem hj')) (hc j hj')
        · have hk' : k < υs.length := by simpa using hk
          simpa only [List.getElem_map] using
            (SharedDTF.substEmpty hD hS (h k hk')).1 (hsυ _ (List.getElem_mem hk'))
              (htυ _ (List.getElem_mem (hlenυ ▸ hk')))
      · obtain ⟨htυ, -⟩ := ht.cons
        obtain ⟨hsυ, hsm⟩ := hs.cons
        rw [Value.substEmpty_cons]
        refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
          (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsm _ (List.getElem_mem (hlenτ ▸ hj))) (hc j hj)
        · simpa only [List.getElem_map] using
            (SharedDTF.substEmpty hD hS (h k hk)).2 (htυ _ (List.getElem_mem hk))
              (hsυ _ (List.getElem_mem (hlenυ ▸ hk)))
  | .consAdt (T_d := T_d) (n := n) (αs' := αs') (τs := ms) (τs' := τs') (υs := υs)
      he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h => by
      have ih := fun k hk => SharedDTF.substEmpty hD hS (h k hk)
      subst he₀ he₁ hτf
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨hsυ, hsm⟩ := hs.cons
        have htf := CallWF.fields hD (n := n) hd ht
        rw [Value.substEmpty_cons]
        refine .consAdt rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => ?_) hn rfl
          (by simpa using hlenυ) (fun k hk => ?_)
        · have hj' : j < ms.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsm _ (List.getElem_mem hj')) (hc j hj')
        · have hk' : k < υs.length := by simpa using hk
          simpa only [List.getElem_map] using
            (ih k hk').1 (hsυ _ (List.getElem_mem hk'))
              (htf k (hlenυ ▸ hk'))
      · obtain ⟨htυ, -⟩ := ht.cons
        have hsf := CallWF.fields hD (n := n) hd hs
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := n) (τs := τs') (γ := γ)
          hlenα
        rw [Value.substEmpty_adt]
        refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
          (fun j hj => ?_) hn rfl (by simpa [← hcomm] using hlenυ) (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsτ _ (List.getElem_mem (hlenτ ▸ hj))).2 (hc j hj)
        · simp only [← hcomm, List.getElem_map]
          exact (ih k hk).2 (htυ _ (List.getElem_mem hk))
            (hsf k (hlenυ ▸ hk))
  | .adtStruct (T_d := T_d) (αs := αs) (τs := τs) (τs' := ms) (υs := υs)
      he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h => by
      have ih := fun k hk => SharedDTF.substEmpty hD hS (h k hk)
      subst he₀ he₁ hτf
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨htυ, -⟩ := ht.cons
        have hsf := CallWF.fields hD (n := 0) hd hs
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := 0) (τs := τs) (γ := γ)
          hlenα
        rw [Value.substEmpty_adt]
        refine .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
          (fun j hj => ?_) rfl (by simpa [← hcomm] using hlenυ) (fun k hk => ?_)
        · have hj' : j < τs.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsτ _ (List.getElem_mem hj')).2 (hc j hj')
        · have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [← hcomm] using hk
          simp only [← hcomm, List.getElem_map]
          exact (ih k hk').1 (hsf k hk')
            (htυ _ (List.getElem_mem (hlenυ ▸ hk')))
      · obtain ⟨hsυ, hsm⟩ := hs.cons
        have htf := CallWF.fields hD (n := 0) hd ht
        rw [Value.substEmpty_cons]
        refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlenτ) (fun j hj => ?_) rfl
          (by simpa using hlenυ) (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsm _ (List.getElem_mem (hlenτ ▸ hj))) (hc j hj)
        · simpa only [List.getElem_map] using
            (ih k hk).2 (htf k hk)
              (hsυ _ (List.getElem_mem (hlenυ ▸ hk)))
  | .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc h => by
      subst he₀ he₁
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · have hsf := CallWF.fields hD (n := 0) hd hs
        have htf := CallWF.fields hD (n := 0) hd ht
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := 0) (τs := τs) (γ := γ)
          hlenα
        rw [Value.substEmpty_adt]
        refine SharedSubtype.adtStructAdt_core rfl rfl hd hone (by simpa using hlenα) hlenα'
          (by simpa using hlenτ) (fun j hj => ?_) (fun k hk => ?_)
        · have hj' : j < τs.length := by simpa using hj
          simpa only [List.getElem_map] using
            Compat.substEmpty_left hD (hsτ _ (List.getElem_mem hj')).2 (hc j hj')
        · have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [← hcomm] using hk
          simp only [← hcomm, List.getElem_map]
          exact (SharedDTF.substEmpty hD hS (h k hk')).1 (hsf k hk') (htf k _)
      · have hsf := CallWF.fields hD (n := 0) hd hs
        have htf := CallWF.fields hD (n := 0) hd ht
        obtain ⟨-, -, -, -, hsτ, -, -⟩ := hs.adt
        have hcomm := TypeDecl.fieldTypes_substEmpty hD hd (n := 0) (τs := τs') (γ := γ)
          hlenα'
        rw [Value.substEmpty_adt]
        refine SharedSubtype.adtStructAdt_core rfl rfl hd hone hlenα (by simpa using hlenα')
          (by simpa using hlenτ) (fun j hj => ?_) (fun k hk => ?_)
        · simpa only [List.getElem_map] using
            Compat.substEmpty_right hD (hsτ _ (List.getElem_mem (hlenτ ▸ hj))).2 (hc j hj)
        · simp only [← hcomm, List.getElem_map]
          exact (SharedDTF.substEmpty hD hS (h k hk)).2 (htf k hk) (hsf k _)
  | .fnPtr (τs := τs) (τs' := τs') he₀ he₁ hlen hs' h => by
      subst he₀ he₁
      have ih := SharedDTF.substEmpty hD hS h
      refine ⟨fun hs ht => ?_, fun ht hs => ?_⟩
      · obtain ⟨hsi, hso⟩ := hs.fnPtr
        obtain ⟨hti, hto⟩ := ht.fnPtr
        rw [Value.substEmpty_fnPtr]
        refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih.1 hso hto)
        have hk' : k < τs.length := by simpa using hk
        simpa only [List.getElem_map] using
          (SharedDTF.substEmpty hD hS (hs' k hk')).2 (hti _ (List.getElem_mem (hlen ▸ hk')))
            (hsi _ (List.getElem_mem hk'))
      · obtain ⟨hti, hto⟩ := ht.fnPtr
        obtain ⟨hsi, hso⟩ := hs.fnPtr
        rw [Value.substEmpty_fnPtr]
        refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih.2 hto hso)
        simpa only [List.getElem_map] using
          (SharedDTF.substEmpty hD hS (hs' k hk)).1 (hsi _ (List.getElem_mem (hlen ▸ hk)))
            (hti _ (List.getElem_mem hk))

/-- **Polarity lemma**, variance-indexed shared subtyping. -/
private theorem SharedVDTF.substEmpty {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {PT : Option Lifetime → Prop}
    (hS : SubstEmptyCtx Γ γ PT) {q : Variance} {a b : Value} :
    SharedVDTF D Δ Γ q a b → SubstEmptyPol D Δ γ PT (SharedSubtypeV D Δ Γ q) a b
  | .covariant h =>
      ⟨fun hs ht => .covariant ((SharedDTF.substEmpty hD hS h).1 hs ht),
        fun ht hs => .covariant ((SharedDTF.substEmpty hD hS h).2 ht hs)⟩
  | .contravariant h =>
      ⟨fun hs ht => .contravariant ((SharedDTF.substEmpty hD hS h).2 ht hs),
        fun ht hs => .contravariant ((SharedDTF.substEmpty hD hS h).1 hs ht)⟩
  | .invariant h h' =>
      ⟨fun hs ht => .invariant ((SharedDTF.substEmpty hD hS h).1 hs ht)
          ((SharedDTF.substEmpty hD hS h').2 ht hs),
        fun ht hs => .invariant ((SharedDTF.substEmpty hD hS h).2 ht hs)
          ((SharedDTF.substEmpty hD hS h').1 hs ht)⟩


end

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
    SharedDTF D Δ Γ a b → ∀ {P P' : Option Lifetime → Prop},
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
  | .fnPtr he₀ he₁ hlen hs' h => by
      intro hs ht _
      subst he₀ he₁
      obtain ⟨hsi, hso⟩ := hs.fnPtr
      obtain ⟨hti, hto⟩ := ht.fnPtr
      exact .fnPtr rfl rfl hlen (fun k hk =>
        SharedDTF.toSubtypeDTF hD (hs' k hk) (hti _ (List.getElem_mem (hlen ▸ hk)))
          (hsi _ (List.getElem_mem hk)) ∅)
        (SharedDTF.toSubtypeDTF hD h hso hto ∅)

/-- The variance-indexed companion of `SharedDTF.toSubtypeDTF`. -/
theorem SharedVDTF.toSubtypeVDTF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {q : Variance} {a b : Value} :
    SharedVDTF D Δ Γ q a b → ∀ {P P' : Option Lifetime → Prop},
      CallWF D Δ P a → CallWF D Δ P' b → SubtypeVDTF D Δ Γ q a b
  | .covariant h => fun hs ht => .covariant (SharedDTF.toSubtypeDTF hD h hs ht ∅)
  | .contravariant h => fun hs ht => .contravariant (SharedDTF.toSubtypeDTF hD h ht hs ∅)
  | .invariant h h' => fun hs ht =>
      .invariant (SharedDTF.toSubtypeDTF hD h hs ht ∅) (SharedDTF.toSubtypeDTF hD h' ht hs ∅)

end

end BorrowCheck.BC

end
