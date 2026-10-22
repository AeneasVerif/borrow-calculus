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
    only changes its layout annotations. The type is closed: compatibility only
    relates free lifetimes. -/
theorem Value.layoutEquivalent_mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {k : Option Lifetime → Option Lifetime} (hk0 : k none = none) :
    ∀ τ : Value, τ.WellFormedL D Δ → τ.Closed → (∀ x ∈ τ.lifetimes, k (some x) = some x) →
      Value.LayoutEquivalent D τ (τ.mapOptLifetimes k) := by
  suffices key : ∀ τ : Value, ∀ k : Option Lifetime → Option Lifetime, k none = none →
      τ.WellFormedL D Δ → τ.Closed → (∀ x ∈ τ.lifetimes, k (some x) = some x) →
      Value.LayoutEquivalent D τ (τ.mapOptLifetimes k) from fun τ => key τ k hk0
  have hlist : ∀ τs : List Value,
      (∀ τ ∈ τs, ∀ k : Option Lifetime → Option Lifetime, k none = none →
        τ.WellFormedL D Δ → τ.Closed → (∀ x ∈ τ.lifetimes, k (some x) = some x) →
        Value.LayoutEquivalent D τ (τ.mapOptLifetimes k)) →
      ∀ k : Option Lifetime → Option Lifetime, k none = none →
      (∀ τ ∈ τs, τ.WellFormedL D Δ) → (∀ τ ∈ τs, τ.Closed) →
      (∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k (some x) = some x) →
      ∀ i (hi : i < τs.length) (hi' : i < (τs.map (Value.mapOptLifetimes k)).length),
        Value.LayoutEquivalent D τs[i] (τs.map (Value.mapOptLifetimes k))[i] := by
    intro τs ih k hk0 hw hc hk i hi _
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem hi) k hk0 (hw _ (List.getElem_mem hi))
      (hc _ (List.getElem_mem hi)) (hk _ (List.getElem_mem hi))
  have hcompat : ∀ (k : Option Lifetime → Option Lifetime) (τ : Value), τ.WellFormedL D Δ →
      τ.Closed → Compat D τ (τ.mapOptLifetimes k) := fun k τ hw hc =>
    Value.compat_mapOptLifetimesRec hD k hw hc (Value.LC_mapOptLifetimes k τ hc)
  have hfix : ∀ k : Option Lifetime → Option Lifetime, k none = none → ∀ α : Option LftVar,
      (∀ x ∈ LftVar.freeLifetimes α, k (some x) = some x) → LftVar.mapFree k α = α :=
    fun k hk0 α hα => LftVar.mapFree_eq_self (k := k) hk0 (α := α) hα
  intro τ
  induction τ using Value.induct_open with
  | lit | var | symbolic =>
      intro k hk0 _ _ _
      exact .refl (by simp only [Value.mapOptLifetimes])
  | tuple τs ih =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.tuple_iff] at hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes] at hk
      exact .tuple rfl (by simp only [Value.mapOptLifetimes]) (by simp)
        (fun i hi => hlist τs ih k hk0 hw hc (fix_foldl hk) i hi (by simpa using hi))
  | mutBorrow α p c ihp ihc =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix k hk0 α (fun x hx => hk x (Or.inl (Or.inl hx)))]
      exact .mutBorrow rfl rfl (ihp k hk0 hw.2.1 hc.2.1 (fun x hx => hk x (Or.inl (Or.inr hx))))
        (ihc k hk0 hw.2.2 hc.2.2 (fun x hx => hk x (Or.inr hx)))
  | shrBorrow α τ ih =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.shrBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix k hk0 α (fun x hx => hk x (Or.inl hx))]
      exact .shrBorrow rfl rfl (ih k hk0 hw hc.2 (fun x hx => hk x (Or.inr hx)))
  | mutLoan α τ ih =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix k hk0 α (fun x hx => hk x (Or.inl hx))]
      exact .mutLoan rfl rfl (ih k hk0 hw hc.2 (fun x hx => hk x (Or.inr hx)))
  | shrLoan α τ ih =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix k hk0 α (fun x hx => hk x (Or.inl hx))]
      exact .shrLoan rfl rfl (ih k hk0 hw hc.2 (fun x hx => hk x (Or.inr hx)))
  | resBorrow α p β f ihp ihf =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix k hk0 α (fun x hx => hk x (Or.inl (Or.inl (Or.inl hx)))),
        hfix k hk0 β (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resBorrow rfl rfl
        (ihp k hk0 hw.2.1 hc.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx)))))
        (ihf k hk0 hw.2.2 hc.2.2.2 (fun x hx => hk x (Or.inr hx)))
  | resLoan α p c β f ihp ihc ihf =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix k hk0 α (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        hfix k hk0 β (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resLoan rfl rfl
        (ihp k hk0 hw.2.2.1 hc.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
        (ihc k hk0 hw.2.2.2.1 hc.2.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx)))))
        (ihf k hk0 hw.2.2.2.2 hc.2.2.2.2 (fun x hx => hk x (Or.inr hx)))
  | box τ ih =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.box_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes] at hk
      exact .box rfl (by simp only [Value.mapOptLifetimes]) (ih k hk0 hw hc hk)
  | adt T αs τs ih =>
      intro k hk0 hw hc hk
      rw [Value.WellFormedL.adt_iff] at hw
      obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      have hαs : αs.map (LftVar.mapFree k) = αs := by
        refine (List.map_congr_left (g := id) (fun α hα => hfix k hk0 α (fun x hx => hk x (Or.inl ?_)))).trans
          (List.map_id αs)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hx⟩
      simp only [Value.mapOptLifetimes, hαs]
      exact .adt rfl rfl hd (by simp)
        (fun i hi => hlist τs ih k hk0 hws hc.2 (fix_foldl (fun x hx => hk x (Or.inr hx))) i hi
          (by simpa using hi))
  | cons T n τs υs _ ihυ =>
      intro k hk0 hw hc hk
      rw [Value.WellFormedL.cons_iff] at hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (fun i hi => hlist υs ihυ k hk0 hw.2.2 hc.2 (fix_foldl hk) i hi (by simpa using hi))
      simp only [List.getElem_map]
      exact hcompat k _ (hw.1 _ (List.getElem_mem hi)) (hc.1 _ (List.getElem_mem hi))
  | bot τ _ =>
      intro k hk0 hw hc _
      simp only [Value.WellFormedL.bot_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact .bot rfl (by simp only [Value.mapOptLifetimes]) (hcompat k τ hw hc)
  | fnPtr n C τs τ _ _ ihopen =>
      intro k hk0 hw hc hk
      classical
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Value.fnPtr n C τs τ).allLifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimes k).allLifetimes) n
      let k' : Option Lifetime → Option Lifetime := fun o =>
        match o with
        | some a => if a ∈ ηs then some a else k (some a)
        | none => none
      have hk'0 : k' none = none := rfl
      have hk'η : ∀ a ∈ ηs, k' (some a) = some a := fun a ha => by simp [k', ha]
      have hηmap : (ηs.map some).map k' = ηs.map some := by
        simp only [List.map_map]
        exact List.map_congr_left (fun a ha => hk'η a ha)
      have hcomp : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ x.allLifetimes,
          a ∈ (Value.fnPtr n C τs τ).allLifetimes := by
        intro x hx a ha
        simp only [Value.allLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx ha))
        · exact Or.inr ha
      have hagree : ∀ x, (x ∈ τs ∨ x = τ) → x.mapOptLifetimes k' = x.mapOptLifetimes k := by
        intro x hx
        refine Value.mapOptLifetimes_congr (hk'0.trans hk0.symm) x (fun a ha => ?_)
        have ha' : a ∉ ηs := fun haη => hfr a haη (Finset.mem_union_left _ (hcomp x hx a ha))
        simp [k', ha']
      have hopen : ∀ x, (x ∈ τs ∨ x = τ) →
          (x.mapOptLifetimes k).openBody (ηs.map some) =
            (x.openBody (ηs.map some)).mapOptLifetimes k' := by
        intro x hx
        simp only [Value.openBody]
        rw [Value.mapOptLifetimes_openLft, hηmap, hagree x hx]
      have hwo := Value.WellFormedL.fnPtr_open hD hw hc (ηs.map some) (by simpa using hlenη)
      have hcl := hc
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl
      have hβ : (ηs.map some).length = n := by simpa using hlenη
      have hfixO : ∀ x, (x ∈ τs ∨ x = τ) →
          ∀ a ∈ (x.openBody (ηs.map some)).lifetimes, k' (some a) = some a := by
        intro x hx a ha
        rcases (Value.mem_lifetimes_openLft ηs x 0 a).2 ha with ha | ha
        · have ha' : a ∉ ηs := fun haη => hfr a haη (Finset.mem_union_left _
            (hcomp x hx a (Value.lifetimes_subset_allLifetimes x ha)))
          have hk' : k (some a) = some a := hk a (by
            simp only [Value.lifetimes, Finset.mem_union]
            rcases hx with hx | rfl
            · exact Or.inl (Or.inr ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨x, hx, ha⟩)))
            · exact Or.inr ha)
          simp [k', ha', hk']
        · exact hk'η a ha
      have hC : LftVarConstraint.mapFree k C = C := by
        simp only [LftVarConstraint.mapFree]
        conv_rhs => rw [← List.map_id C]
        refine List.map_congr_left (fun c hc' => ?_)
        have hs := hfix k hk0 c.shorter (fun x hx => hk x (by
          simp only [Value.lifetimes, Finset.mem_union]
          exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inl hx⟩))))
        have hl := hfix k hk0 c.longer (fun x hx => hk x (by
          simp only [Value.lifetimes, Finset.mem_union]
          exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inr hx⟩))))
        simp only [hs, hl, id]
      simp only [Value.mapOptLifetimes, hC]
      refine Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
        (fun a ha => by simpa [Value.mapOptLifetimes, hC] using hfr a ha) (fun i hi => ?_) ?_
      · have hx : τs[i] ∈ τs ∨ τs[i] = τ := Or.inl (List.getElem_mem hi)
        simp only [List.getElem_map]
        rw [hopen _ hx]
        exact (ihopen 0 (ηs.map some)).1 _ (List.getElem_mem hi) k' hk'0
          (hwo.2.1 _ (List.getElem_mem hi)) (Value.LC_openBody hβ (hcl.2.1 _ (List.getElem_mem hi)))
          (hfixO _ hx)
      · rw [hopen τ (Or.inr rfl)]
        exact (ihopen 0 (ηs.map some)).2 k' hk'0 hwo.2.2 (Value.LC_openBody hβ hcl.2.2)
          (hfixO τ (Or.inr rfl))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k hk0 hw hc hk
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      exact .ifThenElse rfl (by simp only [Value.mapOptLifetimes])
        (ih₀ k hk0 hw.2.1 hc.1 (fun x hx => hk x (Or.inl hx)))
        (ih₁ k hk0 hw.2.2 hc.2 (fun x hx => hk x (Or.inr hx)))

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
noncomputable def keepArgs (F : Finset Lifetime) : List (Option Lifetime) :=
  F.toList.map (fun β => some β)

private theorem lftArg_keepArgs {F : Finset Lifetime} {a : Lifetime} :
    (lftDecl F).lftArg (keepArgs F) a = if a ∈ F then some a else none := by
  split
  · exact lftDecl_lftArg (σ := fun β => β) ‹_›
  · exact lftDecl_lftArg_none ‹_›

private theorem substLftVar_keepArgs {F : Finset Lifetime} (x : Option LftVar) :
    (lftDecl F).substLftVar ((keepArgs F).map LftVar.ofOpt) (LftVar.mapFree (fun a => a) x) =
      LftVar.mapFree (keepIn F) x := by
  rcases x with _ | (a | b)
  · rfl
  · simp only [LftVar.mapFree, LftVar.ofOpt, Option.map_some, TypeDecl.substLftVar]
    rw [← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl, lftArg_keepArgs]
    simp only [keepIn, Option.bind_some]
    split
    · rfl
    · rfl
  · rfl

private theorem substDecl_keepArgs {F : Finset Lifetime} (τ : Value) :
    τ.substDecl (lftDecl F) ((keepArgs F).map LftVar.ofOpt) [] = τ.mapOptLifetimes (keepIn F) := by
  have h := mapOptLifetimes_substDecl (LftVar.map_map_ofOpt_shift 0 (keepArgs F))
    substLftVar_keepArgs τ
  rwa [Value.mapOptLifetimes_id] at h

private theorem image_keepArgs {F : Finset Lifetime} {Α : LftSet}
    (hΑ : ∀ β, some β ∈ Α → β ∈ F) :
    Α.image (·.bind ((lftDecl F).lftArg (keepArgs F))) = Α := by
  have hpoint : ∀ β ∈ Α, β.bind ((lftDecl F).lftArg (keepArgs F)) = β := by
    intro β hβ
    rcases β with _ | b
    · rfl
    · simp only [Option.bind_some, lftArg_keepArgs, if_pos (hΑ b hβ)]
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
  have hdead' : ∀ {α : Option Lifetime}, LftDead Γ α →
      LftDead Γ' (α.bind ((lftDecl F).lftArg (keepArgs F))) := by
    intro α hα
    cases hα with
    | empty => exact .empty
    | @mem a hn =>
        show LftDead Γ' ((lftDecl F).lftArg (keepArgs F) a)
        rw [lftArg_keepArgs]
        split
        · exact .mem (hdead a ‹_› hn)
        · exact .empty
  have hlft : LftSubstOk (lftDecl F) (keepArgs F) Γ Γ' := by
    refine ⟨?_, hdead'⟩
    intro α β hl
    induction hl with
    | refl he => exact .refl (congrArg (·.bind ((lftDecl F).lftArg (keepArgs F))) he)
    | @assum a b hc =>
        show LftLe Γ' ((lftDecl F).lftArg (keepArgs F) a) ((lftDecl F).lftArg (keepArgs F) b)
        rw [lftArg_keepArgs, lftArg_keepArgs,
          if_pos (hF (Γ.liveValid ⟨a, b⟩ hc).1), if_pos (hF (Γ.liveValid ⟨a, b⟩ hc).2)]
        exact .assum (hcon _ hc)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hdead' hd)
  exact ⟨hlft, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa, by simp [lftDecl],
    fun v hv => by simp at hv,
    fun a hca => by rw [lftDecl_tyArg]; exact Value.Callable.var rfl hca,
    fun a ha => Or.inr ha⟩

/-- `keepIn F` only renames the layout annotations of a type whose other
    lifetimes lie in `F`. -/
theorem Value.layoutEquivalent_keepIn {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {F : Finset Lifetime} {τ : Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hτ : τ.lifetimes ⊆ F) :
    Value.LayoutEquivalent D τ (τ.mapOptLifetimes (keepIn F)) :=
  Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw hc
    (fun x hx => by simp [keepIn, hτ hx])

/-- Subtyping, transported along `lftDecl F`. -/
theorem Subtype.keep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {F : Finset Lifetime} {Α : LftSet} {τ₀ τ₁ : Value}
    (hF : Γ.live ⊆ F) (hcon : ∀ c ∈ Γ.constraints, c ∈ Γ'.constraints)
    (hdead : ∀ x ∈ F, x ∉ Γ.live → x ∉ Γ'.live)
    (hΑ : ∀ β, some β ∈ Α → β ∈ F)
    (h₀ : τ₀.lifetimes ⊆ F) (h₁ : τ₁.lifetimes ⊆ F)
    (hw₀ : τ₀.WellFormedL D Δ) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (hcs₀ : τ₀.WellFormedCS D Δ)
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    Subtype D Δ Γ' Α τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedL D Δ := (h.wellFormedL_iff hD).mp hw₀
  have hcs₁ : τ₁.WellFormedCS D Δ := (h.wf_fwd hD (hw₀.toWF hc₀ hcs₀)).toCS
  have hs := Subtype.substDeclCS hD h Γ' (SubstOk.keep (Δ := Δ) hF hcon hdead)
    (hw₀.toWF hc₀ hcs₀) (hw₁.toWF hc₁ hcs₁)
  rw [image_keepArgs hΑ, substDecl_keepArgs, substDecl_keepArgs] at hs
  have he₀ := Value.layoutEquivalent_keepIn hD hw₀ hc₀ h₀
  have he₁ := Value.layoutEquivalent_keepIn hD hw₁ hc₁ h₁
  have hw₀' := (Compat.wellFormedL_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₀ hc₀
    (Value.LC_mapOptLifetimes _ τ₀ hc₀))).mp hw₀
  have hw₁' := (Compat.wellFormedL_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₁ hc₁
    (Value.LC_mapOptLifetimes _ τ₁ hc₁))).mp hw₁
  exact .transRule (he₀.subtypeRecCS hD Δ Γ' Α hc₀ (by lcv_close) hw₀ hw₀' hcs₀
      (Value.WellFormedCS.mapOpt _ _ hcs₀)).1
    (.transRule hs (he₁.subtypeRecCS hD Δ Γ' Α hc₁ (by lcv_close) hw₁ hw₁' hcs₁
      (Value.WellFormedCS.mapOpt _ _ hcs₁)).2)

/-- Shared subtyping, transported along `lftDecl F`. -/
theorem SharedSubtype.keep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {F : Finset Lifetime} {τ₀ τ₁ : Value}
    (hF : Γ.live ⊆ F) (hcon : ∀ c ∈ Γ.constraints, c ∈ Γ'.constraints)
    (hdead : ∀ x ∈ F, x ∉ Γ.live → x ∉ Γ'.live)
    (h₀ : τ₀.lifetimes ⊆ F) (h₁ : τ₁.lifetimes ⊆ F)
    (hw₀ : τ₀.WellFormedL D Δ) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (hcs₀ : τ₀.WellFormedCS D Δ)
    (h : SharedSubtype D Δ Γ τ₀ τ₁) :
    SharedSubtype D Δ Γ' τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedL D Δ := (h.wellFormedL_iff hD).mp hw₀
  have hcs₁ : τ₁.WellFormedCS D Δ := (h.wf_fwd hD (hw₀.toWF hc₀ hcs₀)).toCS
  have hs := SharedSubtype.substDecl hD h Γ' (SubstOk.keep (Δ := Δ) hF hcon hdead)
    (hw₀.toLayout hc₀) (hw₁.toLayout hc₁)
  rw [substDecl_keepArgs, substDecl_keepArgs] at hs
  have he₀ := Value.layoutEquivalent_keepIn hD hw₀ hc₀ h₀
  have he₁ := Value.layoutEquivalent_keepIn hD hw₁ hc₁ h₁
  have hw₀' := (Compat.wellFormedL_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₀ hc₀
    (Value.LC_mapOptLifetimes _ τ₀ hc₀))).mp hw₀
  have hw₁' := (Compat.wellFormedL_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw₁ hc₁
    (Value.LC_mapOptLifetimes _ τ₁ hc₁))).mp hw₁
  exact .transRule ((he₀.subtypeRecCS hD Δ Γ' ∅ hc₀ (by lcv_close) hw₀ hw₀' hcs₀
      (Value.WellFormedCS.mapOpt _ _ hcs₀)).1.toSharedRec hD hw₀)
    (.transRule hs ((he₁.subtypeRecCS hD Δ Γ' ∅ hc₁ (by lcv_close) hw₁ hw₁' hcs₁
      (Value.WellFormedCS.mapOpt _ _ hcs₁)).2.toSharedRec hD hw₁'))

/-- Forgettability, transported along `lftDecl F`. -/
theorem Forgettable.keep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {F : Finset Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hF : Γ.live ⊆ F) (hcon : ∀ c ∈ Γ.constraints, c ∈ Γ'.constraints)
    (hdead : ∀ x ∈ F, x ∉ Γ.live → x ∉ Γ'.live)
    (hΑ : ∀ β, some β ∈ Α → β ∈ F)
    (hτ : τ.lifetimes ⊆ F) (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hcs : τ.WellFormedCS D Δ)
    (h : Forgettable D Δ Γ Α inside τ) :
    Forgettable D Δ Γ' Α inside τ := by
  have hs := Forgettable.substDeclCS hD h Γ' (SubstOk.keep (Δ := Δ) hF hcon hdead) (hw.toWF hc hcs)
  rw [image_keepArgs hΑ, substDecl_keepArgs] at hs
  have he := Value.layoutEquivalent_keepIn hD hw hc hτ
  have hw' := (Compat.wellFormedL_iff hD (Value.compat_mapOptLifetimesRec hD (keepIn F) hw hc
    (Value.LC_mapOptLifetimes _ τ hc))).mp hw
  exact Forgettable.of_subtypeRecCS hD hw hc hcs
    (he.subtypeRecCS hD Δ Γ' Α hc (by lcv_close) hw hw' hcs
      (Value.WellFormedCS.mapOpt _ _ hcs)).1 hs

end BorrowCheck.BC

end
