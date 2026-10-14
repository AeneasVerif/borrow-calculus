/-
  BorrowCheck.BC.Proofs.HR.LayoutRename — renaming lifetimes only inside the
  layout annotations.

  A lifetime map fixing every lifetime of `τ` outside the layout annotations
  (`Value.lifetimes`) only changes the layout annotations of `τ`: the image is
  layout-equivalent to `τ` (`Value.layoutEquivalent_mapOptLifetimes`), hence a
  subtype of it in both directions.
-/
module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.HR.LCvSubst

@[expose] public section

namespace BorrowCheck.BC

/-- A lifetime map fixing `∅` and the free lifetime of `α` fixes `α`. -/
theorem LftVar.mapFree_eq_self {k : Option Lifetime → Option Lifetime}
    (hk0 : k none = none) {α : Option LftVar}
    (hk : ∀ x ∈ LftVar.freeLifetimes α, k (some x) = some x) :
    LftVar.mapFree k α = α := by
  rcases α with _ | (a | b)
  · simp [LftVar.mapFree, hk0, LftVar.ofOpt]
  · have := hk a (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp [LftVar.mapFree, this, LftVar.ofOpt]
  · rfl

private theorem fix_foldl {k : Option Lifetime → Option Lifetime} {τs : List Value}
    (hk : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, k (some x) = some x) :
    ∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k (some x) = some x :=
  fun τ hτ x hx => hk x ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨τ, hτ, hx⟩))

/-- A lifetime map fixing the lifetimes of `τ` outside the layout annotations
    only changes its layout annotations. -/
theorem Value.layoutEquivalent_mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {k : Option Lifetime → Option Lifetime} (hk0 : k none = none) :
    ∀ τ : Value, τ.WellFormedRec D Δ → (∀ x ∈ τ.lifetimes, k (some x) = some x) →
      Value.LayoutEquivalent D τ (τ.mapOptLifetimes k) := by
  have hlist : ∀ τs : List Value,
      (∀ τ ∈ τs, τ.WellFormedRec D Δ → (∀ x ∈ τ.lifetimes, k (some x) = some x) →
        Value.LayoutEquivalent D τ (τ.mapOptLifetimes k)) →
      (∀ τ ∈ τs, τ.WellFormedRec D Δ) → (∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k (some x) = some x) →
      ∀ i (hi : i < τs.length) (hi' : i < (τs.map (Value.mapOptLifetimes k)).length),
        Value.LayoutEquivalent D τs[i] (τs.map (Value.mapOptLifetimes k))[i] := by
    intro τs ih hw hk i hi _
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi)) (hk _ (List.getElem_mem hi))
  have hfix := fun α hα => LftVar.mapFree_eq_self (k := k) hk0 (α := α) hα
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic =>
      intro _ _
      exact .refl (by simp only [Value.mapOptLifetimes])
  | tuple τs ih =>
      intro hw hk
      simp only [Value.WellFormedRec.tuple_iff] at hw
      simp only [Value.lifetimes] at hk
      exact .tuple rfl (by simp only [Value.mapOptLifetimes]) (by simp)
        (fun i hi => hlist τs ih hw (fix_foldl hk) i hi (by simpa using hi))
  | mutBorrow α p c ihp ihc =>
      intro hw hk
      simp only [Value.WellFormedRec.mutBorrow_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl (Or.inl hx)))]
      exact .mutBorrow rfl rfl (ihp hw.2.1 (fun x hx => hk x (Or.inl (Or.inr hx))))
        (ihc hw.2.2 (fun x hx => hk x (Or.inr hx)))
  | shrBorrow α τ ih =>
      intro hw hk
      simp only [Value.WellFormedRec.shrBorrow_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl hx))]
      exact .shrBorrow rfl rfl (ih hw (fun x hx => hk x (Or.inr hx)))
  | mutLoan α τ ih =>
      intro hw hk
      simp only [Value.WellFormedRec.mutLoan_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl hx))]
      exact .mutLoan rfl rfl (ih hw (fun x hx => hk x (Or.inr hx)))
  | shrLoan α τ ih =>
      intro hw hk
      simp only [Value.WellFormedRec.shrLoan_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl hx))]
      exact .shrLoan rfl rfl (ih hw (fun x hx => hk x (Or.inr hx)))
  | resBorrow α p β f ihp ihf =>
      intro hw hk
      simp only [Value.WellFormedRec.resBorrow_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl (Or.inl (Or.inl hx)))),
        hfix β (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resBorrow rfl rfl (ihp hw.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx)))))
        (ihf hw.2.2 (fun x hx => hk x (Or.inr hx)))
  | resLoan α p c β f ihp ihc ihf =>
      intro hw hk
      simp only [Value.WellFormedRec.resLoan_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        hfix β (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resLoan rfl rfl
        (ihp hw.2.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
        (ihc hw.2.2.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx)))))
        (ihf hw.2.2.2.2 (fun x hx => hk x (Or.inr hx)))
  | box τ ih =>
      intro hw hk
      simp only [Value.WellFormedRec.box_iff] at hw
      simp only [Value.lifetimes] at hk
      exact .box rfl (by simp only [Value.mapOptLifetimes]) (ih hw hk)
  | adt T αs τs ih =>
      intro hw hk
      rw [Value.WellFormedRec.adt_iff] at hw
      obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      have hαs : αs.map (LftVar.mapFree k) = αs := by
        refine (List.map_congr_left (g := id) (fun α hα => hfix α (fun x hx => hk x (Or.inl ?_)))).trans
          (List.map_id αs)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hx⟩
      simp only [Value.mapOptLifetimes, hαs]
      exact .adt rfl rfl hd (by simp)
        (fun i hi => hlist τs ih hws (fix_foldl (fun x hx => hk x (Or.inr hx))) i hi
          (by simpa using hi))
  | cons T n τs υs _ ihυ =>
      intro hw hk
      rw [Value.WellFormedRec.cons_iff] at hw
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (fun i hi => hlist υs ihυ hw.2.2 (fix_foldl hk) i hi (by simpa using hi))
      simp only [List.getElem_map]
      exact Value.compat_mapOptLifetimesRec hD k (hw.1 _ (List.getElem_mem hi))
  | bot τ _ =>
      intro hw _
      simp only [Value.WellFormedRec.bot_iff] at hw
      exact .bot rfl (by simp only [Value.mapOptLifetimes])
        (Value.compat_mapOptLifetimesRec hD k hw)
  | fnPtr n C τs τ ihs ih =>
      intro hw hk
      simp only [Value.WellFormedRec.fnPtr_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      have hC : LftVarConstraint.mapFree k C = C := by
        refine (List.map_congr_left (g := id) (fun c hc => ?_)).trans (List.map_id C)
        have hmem : ∀ x, x ∈ LftVar.freeLifetimes c.shorter ∨
            x ∈ LftVar.freeLifetimes c.longer → x ∈ LftVarConstraint.lifetimes C := by
          intro x hx
          exact LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, hx⟩
        rw [hfix c.shorter (fun x hx => hk x (Or.inl (Or.inl (hmem x (Or.inl hx))))),
          hfix c.longer (fun x hx => hk x (Or.inl (Or.inl (hmem x (Or.inr hx)))))]
        rfl
      simp only [Value.mapOptLifetimes, hC]
      exact .fnPtr rfl rfl (by simp)
        (fun i hi => hlist τs ihs hw.1 (fix_foldl (fun x hx => hk x (Or.inl (Or.inr hx)))) i hi
          (by simpa using hi))
        (ih hw.2 (fun x hx => hk x (Or.inr hx)))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw hk
      simp only [Value.WellFormedRec.ifThenElse_iff] at hw
      simp only [Value.lifetimes, Finset.mem_union] at hk
      exact .ifThenElse rfl (by simp only [Value.mapOptLifetimes])
        (ih₀ hw.2.1 (fun x hx => hk x (Or.inl hx)))
        (ih₁ hw.2.2 (fun x hx => hk x (Or.inr hx)))

/-! ### Transport along a context agreeing on finitely many lifetimes

A derivation in `Γ` moves to any `Γ'` keeping the constraints of `Γ` and the
deadness of a finite set `F ⊇ Γ.live` of lifetimes, for types and indices whose
lifetimes outside the layout annotations lie in `F`. It is instantiated through
the declaration `lftDecl F` binding each lifetime of `F` to itself, which sends
every other lifetime to `∅`; this renames only the layout annotations of the
endpoints, which `Value.layoutEquivalent_mapOptLifetimes` absorbs. -/

/-- The lifetime map `lftDecl F` induces: the identity on `F`, `∅` outside. -/
noncomputable def keepIn (F : Finset Lifetime) (o : Option Lifetime) : Option Lifetime :=
  o.bind (fun x => if x ∈ F then some x else none)

/-- The arguments instantiating `lftDecl F` at the identity. -/
noncomputable def keepArgs (F : Finset Lifetime) : List (Option LftVar) :=
  F.toList.map (fun β => some (LftVar.free β))

private theorem keepArgs_shift (F : Finset Lifetime) :
    (keepArgs F).map (·.map (LftVar.shift 0)) = keepArgs F := by
  simp only [keepArgs, List.map_map, Function.comp_def, Option.map_some, LftVar.shift]

private theorem lftArg_keepArgs {F : Finset Lifetime} {a : Lifetime} :
    (lftDecl F).lftArg (keepArgs F) a = if a ∈ F then some (.free a) else none := by
  split
  · exact lftDecl_lftArg (σ := fun β => β) ‹_›
  · exact lftDecl_lftArg_none ‹_›

private theorem substLftVar_keepArgs {F : Finset Lifetime} (x : Option LftVar) :
    (lftDecl F).substLftVar (keepArgs F) (LftVar.mapFree (fun a => a) x) =
      LftVar.mapFree (keepIn F) x := by
  rcases x with _ | (a | b)
  · rfl
  · simp only [LftVar.mapFree, LftVar.ofOpt, Option.map_some, TypeDecl.substLftVar,
      lftArg_keepArgs, keepIn, Option.bind_some]
    split
    · rfl
    · rfl
  · rfl

private theorem substDecl_keepArgs {F : Finset Lifetime} (τ : Value) :
    τ.substDecl (lftDecl F) (keepArgs F) [] = τ.mapOptLifetimes (keepIn F) := by
  have h := mapOptLifetimes_substDecl (keepArgs_shift F) substLftVar_keepArgs τ
  rwa [Value.mapOptLifetimes_id] at h

private theorem image_keepArgs {F : Finset Lifetime} {Α : LftSet}
    (hΑ : ∀ β, some (.free β) ∈ Α → β ∈ F) :
    Α.image ((lftDecl F).substLftVar (keepArgs F)) = Α := by
  have hpoint : ∀ β ∈ Α, (lftDecl F).substLftVar (keepArgs F) β = β := by
    intro β hβ
    rcases β with _ | (b | b)
    · rfl
    · simp only [TypeDecl.substLftVar, lftArg_keepArgs, if_pos (hΑ b hβ)]
    · rfl
  ext β
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [hpoint γ hγ]
    exact hγ
  · intro hβ
    exact ⟨β, hβ, hpoint β hβ⟩

/-- The hypotheses on `Γ'` make `lftDecl F` at the identity an instantiation
    from `Γ` to `Γ'`. -/
theorem SubstOk.keep {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {F : Finset Lifetime}
    (hF : Γ.live ⊆ F) (hcon : ∀ c ∈ Γ.constraints, c ∈ Γ'.constraints)
    (hdead : ∀ x ∈ F, x ∉ Γ.live → x ∉ Γ'.live) :
    SubstOk D Δ Δ (lftDecl F) (keepArgs F) [] Γ Γ' := by
  have hdead' : ∀ {α}, LftDead Γ α → LftDead Γ' ((lftDecl F).substLftVar (keepArgs F) α) := by
    intro α hα
    cases hα with
    | empty => exact .empty
    | @mem a hn =>
        simp only [TypeDecl.substLftVar, lftArg_keepArgs]
        split
        · exact .mem (hdead a ‹_› hn)
        · exact .empty
  have hlft : LftSubstOk (lftDecl F) (keepArgs F) Γ Γ' := by
    refine ⟨?_, hdead', fun γ b he => ?_⟩
    · intro α β hl
      induction hl with
      | refl he => exact .refl (congrArg ((lftDecl F).substLftVar (keepArgs F)) he)
      | @assum a b hc =>
          simp only [TypeDecl.substLftVar, lftArg_keepArgs,
            if_pos (hF (Γ.liveValid ⟨a, b⟩ hc).1), if_pos (hF (Γ.liveValid ⟨a, b⟩ hc).2)]
          exact .assum (hcon _ hc)
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      | deadLe hd => exact .deadLe (hdead' hd)
    · rw [lftArg_keepArgs] at he
      split at he
      · cases he
      · cases he
  exact ⟨hlft, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa,
    fun a _ => by rw [lftDecl_tyArg]; trivial,
    fun a hfa => by rw [lftDecl_tyArg]; exact fun _ _ _ _ _ => .var rfl hfa⟩

/-- `keepIn F` only renames the layout annotations of a type whose other
    lifetimes lie in `F`. -/
theorem Value.layoutEquivalent_keepIn {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {F : Finset Lifetime} {τ : Value} (hw : τ.WellFormedRec D Δ) (hτ : τ.lifetimes ⊆ F) :
    Value.LayoutEquivalent D τ (τ.mapOptLifetimes (keepIn F)) :=
  Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw
    (fun x hx => by simp [keepIn, hτ hx])

/-- Subtyping, transported along `lftDecl F`. -/
theorem Subtype.keep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {F : Finset Lifetime} {Α : LftSet} {τ₀ τ₁ : Value}
    (hF : Γ.live ⊆ F) (hcon : ∀ c ∈ Γ.constraints, c ∈ Γ'.constraints)
    (hdead : ∀ x ∈ F, x ∉ Γ.live → x ∉ Γ'.live)
    (hΑ : ∀ β, some (.free β) ∈ Α → β ∈ F)
    (h₀ : τ₀.lifetimes ⊆ F) (h₁ : τ₁.lifetimes ⊆ F)
    (hw₀ : τ₀.WellFormedRec D Δ) (hlc₀ : τ₀.LCv []) (hlc₁ : τ₁.LCv [])
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    Subtype D Δ Γ' Α τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedRec D Δ := (h.wellFormedRec_iff hD).mp hw₀
  have hs := Subtype.substDecl hD h Γ' (SubstOk.keep (Δ := Δ) hF hcon hdead)
    hw₀.arityOk hw₁.arityOk
  rw [image_keepArgs hΑ, substDecl_keepArgs, substDecl_keepArgs] at hs
  have he₀ := Value.layoutEquivalent_keepIn hD hw₀ h₀
  have he₁ := Value.layoutEquivalent_keepIn hD hw₁ h₁
  have hw₀' := (Compat.wellFormedRec_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₀)).mp hw₀
  have hw₁' := (Compat.wellFormedRec_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₁)).mp hw₁
  exact .transRule (he₀.subtypeRecV hD Δ Γ' Α hlc₀ hw₀ hw₀').1
    (.transRule hs (he₁.subtypeRecV hD Δ Γ' Α hlc₁ hw₁ hw₁').2)

/-- Shared subtyping, transported along `lftDecl F`. -/
theorem SharedSubtype.keep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {F : Finset Lifetime} {τ₀ τ₁ : Value}
    (hF : Γ.live ⊆ F) (hcon : ∀ c ∈ Γ.constraints, c ∈ Γ'.constraints)
    (hdead : ∀ x ∈ F, x ∉ Γ.live → x ∉ Γ'.live)
    (h₀ : τ₀.lifetimes ⊆ F) (h₁ : τ₁.lifetimes ⊆ F)
    (hw₀ : τ₀.WellFormedRec D Δ) (hlc₀ : τ₀.LCv []) (hlc₁ : τ₁.LCv [])
    (h : SharedSubtype D Δ Γ τ₀ τ₁) :
    SharedSubtype D Δ Γ' τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedRec D Δ := (h.wellFormedRec_iff hD).mp hw₀
  have hs := SharedSubtype.substDecl hD h Γ' (SubstOk.keep (Δ := Δ) hF hcon hdead)
    hw₀.arityOk hw₁.arityOk
  rw [substDecl_keepArgs, substDecl_keepArgs] at hs
  have he₀ := Value.layoutEquivalent_keepIn hD hw₀ h₀
  have he₁ := Value.layoutEquivalent_keepIn hD hw₁ h₁
  have hw₀' := (Compat.wellFormedRec_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₀)).mp hw₀
  have hw₁' := (Compat.wellFormedRec_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₁)).mp hw₁
  exact .transRule ((he₀.subtypeRecV hD Δ Γ' ∅ hlc₀ hw₀ hw₀').1.toSharedRec hD hw₀)
    (.transRule hs ((he₁.subtypeRecV hD Δ Γ' ∅ hlc₁ hw₁ hw₁').2.toSharedRec hD hw₁'))

/-- Forgettability, transported along `lftDecl F`. -/
theorem Forgettable.keep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {F : Finset Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hF : Γ.live ⊆ F) (hcon : ∀ c ∈ Γ.constraints, c ∈ Γ'.constraints)
    (hdead : ∀ x ∈ F, x ∉ Γ.live → x ∉ Γ'.live)
    (hΑ : ∀ β, some (.free β) ∈ Α → β ∈ F)
    (hτ : τ.lifetimes ⊆ F) (hw : τ.WellFormedRec D Δ) (hlc : τ.LCv [])
    (h : Forgettable D Δ Γ Α inside τ) :
    Forgettable D Δ Γ' Α inside τ := by
  have hs := Forgettable.substDecl hD h Γ' (SubstOk.keep (Δ := Δ) hF hcon hdead) hw.arityOk
  rw [image_keepArgs hΑ, substDecl_keepArgs] at hs
  have he := Value.layoutEquivalent_keepIn hD hw hτ
  have hw' := (Compat.wellFormedRec_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw)).mp hw
  exact Forgettable.of_subtypeRecV hD hw hlc (he.subtypeRecV hD Δ Γ' Α hlc hw hw').1 hs

end BorrowCheck.BC

end
