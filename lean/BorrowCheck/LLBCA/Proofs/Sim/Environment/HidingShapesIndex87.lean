module

public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.ForgetInversion

@[expose] public section

/-! # The index lemma of "hide, then unfold" (round m87D, task H1a)

Proof-only (`reports/bc3-wD-m87.md`, plan of `reports/bc3-wD-m81.md` cp. 3 – 4). Pure BC.

A trans-free derivation `σ ≤ τ` at the index `Α` (the lifetimes of the target-side shared loans
enclosing the position) **replays at another index `Α'`** when every member of `Α` is dead, or
below a member of `Α'`, or **covered**: below a live member of a third set `B` (in the use, the
value-side index of the fold, `Value.alphaAt`) — provided no reader of the index on the source
is covered (`BC.Ty.Unc_m87D`): no shared loan of the source, read where the derivation can read
the index, has its lifetime below a live member of `B`. The set `B` follows the source like the
value index does (filtered below borrows, `BC.LftSet.filterLe`).

* `BC.LftSet.Covers_m87D`, `BC.LftSet.IdxRel_m87D` (the three-index invariant of m81 cp. 3),
  its transitions (`insert_le`, `filterLe`, `kill`);
* `BC.Ty.ReachShr_m87D` (the shared loans of the source reachable where the derivation can read
  the index, by finite paths; at an ADT through the instantiated field types of any constructor,
  the corner (c3) of m81) and `BC.Ty.Unc_m87D` (none of them covered), its introductions and
  inversions, and its stability under a kill of the context (`BC.Ty.Unc_m87D.kill`);
* **`BC.SubtypeTF.replay_m87D`**: the replay, by induction on the trans-free derivation (the
  shape of `BC.SubtypeTF.retarget_alpha`). Two premises are explicit hypotheses (pure BC replay
  statements, not proved here): the replay of a `Forgettable` premise outside an indirection
  (`BC.ForgetReplay_m87D`; the rules Subtype-Bot and the two Dead-Right rules) and of the core
  relaxation premise of ReservedLoan-Left (`BC.CoreReplay_m87D`). -/

namespace BorrowCheck.BC

/-- Proof-only (round m87D): **`α` is covered by `B`**: below a live member of `B`. -/
def LftSet.Covers_m87D (Γ : LftCtx) (B : LftSet) (α : Option Lifetime) : Prop :=
  ∃ γ ∈ B, LftLe Γ α γ ∧ ¬ LftDead Γ γ

/-- Proof-only (round m87D): **the three-index invariant**: every member of the derivation's
    index `Α` is dead, below a member of the replay index `Α'`, or covered by `B`. -/
def LftSet.IdxRel_m87D (Γ : LftCtx) (B Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Γ β ∨ (∃ γ ∈ Α', LftLe Γ β γ) ∨ LftSet.Covers_m87D Γ B β

/-- Every set is related to itself. -/
theorem LftSet.IdxRel_m87D.self {Γ : LftCtx} {B Α : LftSet} : LftSet.IdxRel_m87D Γ B Α Α :=
  fun β hβ => Or.inr (Or.inl ⟨β, hβ, LftLe.refl⟩)

/-- The index itself as the covering set relates it to any replay index. -/
theorem LftSet.IdxRel_m87D.ofCover {Γ : LftCtx} {Α Α' : LftSet} :
    LftSet.IdxRel_m87D Γ Α Α Α' := by
  intro β hβ
  by_cases hd : LftDead Γ β
  · exact Or.inl hd
  · exact Or.inr (Or.inr ⟨β, hβ, LftLe.refl, hd⟩)

/-- The empty index relates to anything. -/
theorem LftSet.IdxRel_m87D.empty {Γ : LftCtx} {B Α' : LftSet} :
    LftSet.IdxRel_m87D Γ B ∅ Α' :=
  fun _ hβ => absurd hβ (Finset.notMem_empty _)

/-- Under a shared loan (`β ≤ β'`). -/
theorem LftSet.IdxRel_m87D.insert_le {Γ : LftCtx} {B Α Α' : LftSet} {β β' : Option Lifetime}
    (h : LftSet.IdxRel_m87D Γ B Α Α') (hle : LftLe Γ β β') :
    LftSet.IdxRel_m87D Γ B (insert β Α) (insert β' Α') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact Or.inr (Or.inl ⟨β', Finset.mem_insert_self _ _, hle⟩)
  · rcases h γ hγ with hd | ⟨δ, hδ, hle'⟩ | hc
    · exact Or.inl hd
    · exact Or.inr (Or.inl ⟨δ, Finset.mem_insert_of_mem hδ, hle'⟩)
    · exact Or.inr (Or.inr hc)

/-- Below a borrow (or a reservation) of lifetime `μ`: the three sets are filtered. -/
theorem LftSet.IdxRel_m87D.filterLe {Γ : LftCtx} {B Α Α' : LftSet} (μ : Option Lifetime)
    (h : LftSet.IdxRel_m87D Γ B Α Α') :
    LftSet.IdxRel_m87D Γ (LftSet.filterLe Γ μ B) (LftSet.filterLe Γ μ Α)
      (LftSet.filterLe Γ μ Α') := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hd | ⟨δ, hδ, hγδ⟩ | ⟨g, hg, hγg, hgd⟩
  · exact Or.inl (hd.leDead hβγ)
  · exact Or.inr (Or.inl ⟨β, LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, hβγ.trans hγδ⟩,
      LftLe.refl⟩)
  · exact Or.inr (Or.inr ⟨β, LftSet.mem_filterLe.mpr ⟨hv, hle, g, hg, hβγ.trans hγg⟩,
      LftLe.refl, hv.not_dead⟩)

/-- Under a kill of the context. -/
theorem LftSet.IdxRel_m87D.kill {Γ : LftCtx} {B Α Α' : LftSet} (ρ : Option Lifetime)
    (h : LftSet.IdxRel_m87D Γ B Α Α') : LftSet.IdxRel_m87D (Γ.killOpt ρ) B Α Α' := by
  have hk := Ctx.Le.kill_self Γ ρ
  intro β hβ
  rcases h β hβ with hd | ⟨δ, hδ, hle⟩ | ⟨g, hg, hβg, -⟩
  · exact Or.inl (hk.lftDead hd)
  · exact Or.inr (Or.inl ⟨δ, hδ, hk.lftLe hle⟩)
  · by_cases hgd : LftDead (Γ.killOpt ρ) g
    · exact Or.inl (hgd.leDead (hk.lftLe hβg))
    · exact Or.inr (Or.inr ⟨g, hg, hk.lftLe hβg, hgd⟩)

/-- Proof-only (round m87D): **a shared loan of the source type reachable where the derivation
    can read the index**, with the covering set `B'` accumulated along the way. Inductive over
    finite paths: through shared loans and futures of loans, boxes, tuples, constructed ADTs,
    branches of conditionals at the same set; below a borrow or a reservation the set is filtered
    like the derivation's index; a folded ADT is entered through the instantiated field types of
    any constructor (Subtype-Adt-Struct and the round trip compare them at the index). Shared
    borrows, function pointers and leaves are not entered (their rules are index-free). -/
inductive Ty.ReachShr_m87D (D : DeclCtx) (Γ : LftCtx) :
    LftSet → Ty → LftSet → Option LftVar → Prop where
  | here {B : LftSet} {α : Option LftVar} {τ : Ty} : Ty.ReachShr_m87D D Γ B (.shrLoan α τ) B α
  | shrLoan {B B' : LftSet} {α β : Option LftVar} {τ : Ty} :
      Ty.ReachShr_m87D D Γ B τ B' β → Ty.ReachShr_m87D D Γ B (.shrLoan α τ) B' β
  | mutLoan {B B' : LftSet} {α β : Option LftVar} {τ : Ty} :
      Ty.ReachShr_m87D D Γ B τ B' β → Ty.ReachShr_m87D D Γ B (.mutLoan α τ) B' β
  | mutBorrow {B B' : LftSet} {α β : Option LftVar} {τ_p τ_c : Ty} :
      Ty.ReachShr_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? α) B) τ_c B' β →
      Ty.ReachShr_m87D D Γ B (.mutBorrow α τ_p τ_c) B' β
  | resLoanC {B B' : LftSet} {α β γ : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.ReachShr_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? α) B) τ_c B' γ →
      Ty.ReachShr_m87D D Γ B (.resLoan α τ_p τ_c β τ_f) B' γ
  | resLoanF {B B' : LftSet} {α β γ : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.ReachShr_m87D D Γ B τ_f B' γ → Ty.ReachShr_m87D D Γ B (.resLoan α τ_p τ_c β τ_f) B' γ
  | resBorrow {B B' : LftSet} {α β γ : Option LftVar} {τ_p τ_f : Ty} :
      Ty.ReachShr_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? β) B) τ_p B' γ →
      Ty.ReachShr_m87D D Γ B (.resBorrow α τ_p β τ_f) B' γ
  | box {B B' : LftSet} {β : Option LftVar} {τ : Ty} :
      Ty.ReachShr_m87D D Γ B τ B' β → Ty.ReachShr_m87D D Γ B (.box τ) B' β
  | tuple {B B' : LftSet} {β : Option LftVar} {τs : List Ty} {τ : Ty} :
      τ ∈ τs → Ty.ReachShr_m87D D Γ B τ B' β → Ty.ReachShr_m87D D Γ B (.tuple τs) B' β
  | cons {B B' : LftSet} {β : Option LftVar} {T : String} {n : Nat} {τs υs : List Ty} {υ : Ty} :
      υ ∈ υs → Ty.ReachShr_m87D D Γ B υ B' β → Ty.ReachShr_m87D D Γ B (.cons T n τs υs) B' β
  | adt {B B' : LftSet} {β : Option LftVar} {T : String} {αs : List (Option LftVar)}
      {τs : List Ty} {T_d : TypeDecl} {n : Nat} {γs : List (Option Lifetime)} {τ : Ty} :
      D.HasTypeDecl T T_d → τ ∈ T_d.fieldTypesExists n (αs.map LftVar.toFree?) τs γs →
      Ty.ReachShr_m87D D Γ B τ B' β → Ty.ReachShr_m87D D Γ B (.adt T αs τs) B' β
  | iteL {B B' : LftSet} {β : Option LftVar} {s : SymbolicId} {τ₀ τ₁ : Ty} :
      Ty.ReachShr_m87D D Γ B τ₀ B' β → Ty.ReachShr_m87D D Γ B (.ifThenElse s τ₀ τ₁) B' β
  | iteR {B B' : LftSet} {β : Option LftVar} {s : SymbolicId} {τ₀ τ₁ : Ty} :
      Ty.ReachShr_m87D D Γ B τ₁ B' β → Ty.ReachShr_m87D D Γ B (.ifThenElse s τ₀ τ₁) B' β
  | variants {B B' : LftSet} {β : Option LftVar} {T : String} {τs : List Ty}
      {V : List (Option (List Ty))} {υs : List Ty} {υ : Ty} :
      some υs ∈ V → υ ∈ υs → Ty.ReachShr_m87D D Γ B υ B' β →
      Ty.ReachShr_m87D D Γ B (.variants T τs V) B' β

/-- Proof-only (round m87D): **no reader of the index on the source type is covered**: every
    reachable shared loan (`BC.Ty.ReachShr_m87D`) is dead or not covered by the set accumulated
    on its path. A negative statement over finite paths, so recursive ADTs are no obstacle. -/
def Ty.Unc_m87D (D : DeclCtx) (Γ : LftCtx) (B : LftSet) (τ : Ty) : Prop :=
  ∀ (B' : LftSet) (β : Option LftVar), Ty.ReachShr_m87D D Γ B τ B' β →
    LftDead Γ (LftVar.toFree? β) ∨ ¬ LftSet.Covers_m87D Γ B' (LftVar.toFree? β)

/-! ## Introductions and inversions -/

namespace Ty.Unc_m87D

variable {D : DeclCtx} {Γ : LftCtx} {B : LftSet}

theorem lit {τ : Literal.Ty} : Ty.Unc_m87D D Γ B (.lit τ) := fun _ _ h => nomatch h

theorem mutLoan {α : Option LftVar} {τ : Ty} (h : Ty.Unc_m87D D Γ B τ) :
    Ty.Unc_m87D D Γ B (.mutLoan α τ) := by
  intro B' β hr
  cases hr with
  | mutLoan hr => exact h B' β hr

theorem mutBorrow {α : Option LftVar} {τ_p τ_c : Ty}
    (h : Ty.Unc_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? α) B) τ_c) :
    Ty.Unc_m87D D Γ B (.mutBorrow α τ_p τ_c) := by
  intro B' β hr
  cases hr with
  | mutBorrow hr => exact h B' β hr

theorem inv_shrLoan {α : Option LftVar} {τ : Ty} (h : Ty.Unc_m87D D Γ B (.shrLoan α τ)) :
    (LftDead Γ (LftVar.toFree? α) ∨ ¬ LftSet.Covers_m87D Γ B (LftVar.toFree? α)) ∧
      Ty.Unc_m87D D Γ B τ :=
  ⟨h B α .here, fun B' β hr => h B' β (.shrLoan hr)⟩

theorem inv_mutLoan {α : Option LftVar} {τ : Ty} (h : Ty.Unc_m87D D Γ B (.mutLoan α τ)) :
    Ty.Unc_m87D D Γ B τ :=
  fun B' β hr => h B' β (.mutLoan hr)

theorem inv_mutBorrow {α : Option LftVar} {τ_p τ_c : Ty}
    (h : Ty.Unc_m87D D Γ B (.mutBorrow α τ_p τ_c)) :
    Ty.Unc_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? α) B) τ_c :=
  fun B' β hr => h B' β (.mutBorrow hr)

theorem inv_resLoan {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (h : Ty.Unc_m87D D Γ B (.resLoan α τ_p τ_c β τ_f)) :
    Ty.Unc_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? α) B) τ_c ∧ Ty.Unc_m87D D Γ B τ_f :=
  ⟨fun B' γ hr => h B' γ (.resLoanC hr), fun B' γ hr => h B' γ (.resLoanF hr)⟩

theorem inv_resBorrow {α β : Option LftVar} {τ_p τ_f : Ty}
    (h : Ty.Unc_m87D D Γ B (.resBorrow α τ_p β τ_f)) :
    Ty.Unc_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? β) B) τ_p :=
  fun B' γ hr => h B' γ (.resBorrow hr)

theorem inv_box {τ : Ty} (h : Ty.Unc_m87D D Γ B (.box τ)) : Ty.Unc_m87D D Γ B τ :=
  fun B' β hr => h B' β (.box hr)

theorem inv_tuple {τs : List Ty} (h : Ty.Unc_m87D D Γ B (.tuple τs)) :
    ∀ τ ∈ τs, Ty.Unc_m87D D Γ B τ :=
  fun _ hτ B' β hr => h B' β (.tuple hτ hr)

theorem inv_cons {T : String} {n : Nat} {τs υs : List Ty}
    (h : Ty.Unc_m87D D Γ B (.cons T n τs υs)) : ∀ υ ∈ υs, Ty.Unc_m87D D Γ B υ :=
  fun _ hυ B' β hr => h B' β (.cons hυ hr)

theorem inv_variants {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : Ty.Unc_m87D D Γ B (.variants T τs V)) :
    ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.Unc_m87D D Γ B υ :=
  fun _ hυs _ hυ B' β hr => h B' β (.variants hυs hυ hr)

theorem inv_ifThenElse {s : SymbolicId} {τ₀ τ₁ : Ty}
    (h : Ty.Unc_m87D D Γ B (.ifThenElse s τ₀ τ₁)) :
    Ty.Unc_m87D D Γ B τ₀ ∧ Ty.Unc_m87D D Γ B τ₁ :=
  ⟨fun B' β hr => h B' β (.iteL hr), fun B' β hr => h B' β (.iteR hr)⟩

/-- The field types of a folded structure at its own header. -/
theorem inv_adtFields {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Ty} (h : Ty.Unc_m87D D Γ B (.adt T (αs.map LftVar.ofOpt) τs))
    (hd : D.HasTypeDecl T T_d) :
    ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
      Ty.Unc_m87D D Γ B (T_d.fieldTypes 0 αs τs)[k] := by
  intro k hk B' β hr
  have he : T_d.fieldTypesExists 0 αs τs (List.replicate 0 none) = T_d.fieldTypes 0 αs τs :=
    TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
  have hm : (T_d.fieldTypes 0 αs τs)[k] ∈
      T_d.fieldTypesExists 0 ((αs.map LftVar.ofOpt).map LftVar.toFree?) τs
        (List.replicate 0 none) := by
    simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id', he]
    exact List.getElem_mem hk
  exact h B' β (.adt hd hm hr)

/-! ## Stability under a kill of the context -/

/-- The context facts a kill keeps: deadness goes forward, a relation from a lifetime that is not
    dead in the new context comes from the old one. -/
def _root_.BorrowCheck.BC.LftCtx.KillRel_m87D (Γ Γ' : LftCtx) : Prop :=
  (∀ a, LftDead Γ a → LftDead Γ' a) ∧
    ∀ a b, ¬ LftDead Γ' a → LftLe Γ' a b → LftLe Γ a b

theorem _root_.BorrowCheck.BC.LftCtx.killRel_m87D (Γ : LftCtx) (ρ : Option Lifetime) :
    Γ.KillRel_m87D (Γ.killOpt ρ) :=
  ⟨fun _ h => (Ctx.Le.kill_self Γ ρ).lftDead h, fun _ _ hd h => h.kill_not_dead_inv hd⟩

/-- **A path in the new context is a path in the old one**, the accumulated covering sets being
    related as at the start (covers in the new context come from covers in the old one). -/
theorem _root_.BorrowCheck.BC.Ty.ReachShr_m87D.back {Γ Γ' : LftCtx} (hk : Γ.KillRel_m87D Γ')
    {B₁' : LftSet} {τ : Ty} {B₂' : LftSet} {β : Option LftVar}
    (h : Ty.ReachShr_m87D D Γ' B₁' τ B₂' β) :
    ∀ {B₁ : LftSet}, (∀ a, ¬ LftDead Γ' a → LftSet.Covers_m87D Γ' B₁' a →
      LftSet.Covers_m87D Γ B₁ a) →
      ∃ B₂, Ty.ReachShr_m87D D Γ B₁ τ B₂ β ∧
        ∀ a, ¬ LftDead Γ' a → LftSet.Covers_m87D Γ' B₂' a → LftSet.Covers_m87D Γ B₂ a := by
  have hfil : ∀ {B B' : LftSet} (μ : Option Lifetime),
      (∀ a, ¬ LftDead Γ' a → LftSet.Covers_m87D Γ' B' a → LftSet.Covers_m87D Γ B a) →
      ∀ a, ¬ LftDead Γ' a → LftSet.Covers_m87D Γ' (LftSet.filterLe Γ' μ B') a →
        LftSet.Covers_m87D Γ (LftSet.filterLe Γ μ B) a := by
    intro B B' μ hc a ha ⟨δ, hδ, haδ, hδd⟩
    obtain ⟨-, hδμ, g, hg, hδg⟩ := LftSet.mem_filterLe.mp hδ
    have hgd : ¬ LftDead Γ' g := fun hgd => hδd (hgd.leDead hδg)
    obtain ⟨g₀, hg₀, hag₀, -⟩ := hc a ha ⟨g, hg, haδ.trans hδg, hgd⟩
    have haΓ : ¬ LftDead Γ a := fun h => ha (hk.1 a h)
    have hlive : LftLiveOpt Γ a := by
      by_contra hn
      exact haΓ (LftDead.of_not_liveNonempty hn)
    exact ⟨a, LftSet.mem_filterLe.mpr ⟨hlive, hk.2 a μ ha (haδ.trans hδμ), g₀, hg₀, hag₀⟩,
      LftLe.refl, haΓ⟩
  induction h with
  | here => exact fun hc => ⟨_, .here, hc⟩
  | shrLoan _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .shrLoan hr, hc'⟩
  | mutLoan _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .mutLoan hr, hc'⟩
  | @mutBorrow B B' α β τ_p τ_c _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih (hfil (LftVar.toFree? α) hc)
      exact ⟨B₂, .mutBorrow hr, hc'⟩
  | @resLoanC B B' α β γ τ_p τ_c τ_f _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih (hfil (LftVar.toFree? α) hc)
      exact ⟨B₂, .resLoanC hr, hc'⟩
  | resLoanF _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .resLoanF hr, hc'⟩
  | @resBorrow B B' α β γ τ_p τ_f _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih (hfil (LftVar.toFree? β) hc)
      exact ⟨B₂, .resBorrow hr, hc'⟩
  | box _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .box hr, hc'⟩
  | tuple hm _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .tuple hm hr, hc'⟩
  | variants hυs hm _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .variants hυs hm hr, hc'⟩
  | cons hm _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .cons hm hr, hc'⟩
  | adt hd hm _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .adt hd hm hr, hc'⟩
  | iteL _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .iteL hr, hc'⟩
  | iteR _ ih =>
      intro B₁ hc
      obtain ⟨B₂, hr, hc'⟩ := ih hc
      exact ⟨B₂, .iteR hr, hc'⟩

/-- **`Ty.Unc_m87D` under a kill of the context** (same starting set). -/
theorem kill {τ : Ty} (h : Ty.Unc_m87D D Γ B τ) (ρ : Option Lifetime) :
    Ty.Unc_m87D D (Γ.killOpt ρ) B τ := by
  have hk := Γ.killRel_m87D ρ
  intro B' β hr
  obtain ⟨B₂, hr₂, hc⟩ := hr.back hk (B₁ := B)
    (fun a ha ⟨g, hg, hag, hgd⟩ => ⟨g, hg, hk.2 a g ha hag, fun h => hgd (hk.1 g h)⟩)
  by_cases hd : LftDead (Γ.killOpt ρ) (LftVar.toFree? β)
  · exact Or.inl hd
  · refine Or.inr fun hcov => ?_
    rcases h B₂ β hr₂ with h' | h'
    · exact hd (hk.1 _ h')
    · exact h' (hc _ hd hcov)

end Ty.Unc_m87D

/-! ## The replay -/

/-- Proof-only (round m87D): **the replay of a forgettability premise outside an indirection**
    (a hypothesis of `BC.SubtypeTF.replay_m87D`; not proved). Forgettable-SharedLoan reads the
    index at `inside = false` exactly like Subtype-SharedLoan-Subsumed; the obstacle to an
    induction is Forgettable-Subtype, whose intermediate type carries no `Ty.Unc_m87D`
    (`BC.Forgettable.forgetHead` removes it at well-formed types, but the rebuild of an enum ADT
    needs Forgettable-Adt, whose premises `ForgetHead` does not keep). Verdict: TRUE-argued at
    well-formed non-ADT and structure heads (`ForgetHead` inversion, then the structural rules at
    the new index, recursively); UNKNOWN at enums reached through Forgettable-Subtype. -/
def ForgetReplay_m87D (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : LftCtx) (B Α Α' : LftSet) (τ : Ty), Forgettable D Δ Γ Α false τ →
    LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B τ → Forgettable D Δ Γ Α' false τ

/-- Proof-only (round m87D): **the replay of the core relaxation premise of ReservedLoan-Left**
    (a hypothesis of `BC.SubtypeTF.replay_m87D`; not proved). Verdict: TRUE-argued at a
    well-formed current type (`BC.Subtype.toTransFree`, then `BC.SubtypeTF.replay_m87D` itself,
    by an induction on the nesting of ReservedLoan-Left; the current type is a strict subterm of
    the reserved loan). -/
def CoreReplay_m87D (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : LftCtx) (B Α Α' : LftSet) (τ τ' : Ty), Subtype D Δ Γ Α τ τ' →
    LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B τ → Subtype D Δ Γ Α' τ τ'

/-- **H1a — the index lemma** (proved, round m87D, from the two replay hypotheses): a trans-free
    derivation at `Α` replays at `Α'` when every member of `Α` is dead, below a member of `Α'`
    or covered by `B`, and no reader of the index on the source is covered by `B`. -/
theorem SubtypeTF.replay_m87D {D : DeclCtx} {Δ : TyVarCtx} (hF : ForgetReplay_m87D D Δ)
    (hS : CoreReplay_m87D D Δ) {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : SubtypeTF D Δ Γ Α v₀ v₁) :
    ∀ (B Α' : LftSet), LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B v₀ →
      SubtypeTF D Δ Γ Α' v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ (B Α' : LftSet), LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B v₀ →
        SubtypeTF D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants ?variantsStruct
    ?variantsCons ?covariant ?contravariant ?invariant h
  case refl => intro _ _ _ _ he₀ _ _ _ _; exact .refl he₀
  case literalValue =>
      intro _ _ _ _ _ h₀ h₁ _ _ _ _
      exact .literalValue h₀ h₁
  case symbolicElim =>
      intro _ _ _ _ _ _ h₀ h₁ _ _ _ _
      exact .symbolicElim h₀ h₁
  case symbolicSubtype =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih B Α' hI _
      exact .symbolicSubtype he₀ he₁ (ih B Α' hI Ty.Unc_m87D.lit)
  case ifThenElse =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ B Α' hI hU
      obtain ⟨hU₀, hU₁⟩ := (he₀ ▸ hU).inv_ifThenElse
      exact .ifThenElse he₀ he₁ (ih₀ B Α' hI hU₀) (ih₁ B Α' hI hU₁)
  case symbolicLeft =>
      intro _ _ _ _ _ _ he _ ih B Α' hI _
      exact .symbolicLeft he (ih B Α' hI Ty.Unc_m87D.lit)
  case mutBorrow =>
      intro _ _ _ _ α _ _ _ _ _ he₀ he₁ hle hp _ hwf _ ihc B Α' hI hU
      have hUc := (he₀ ▸ hU).inv_mutBorrow
      rw [LftVar.toFree?_bind_free] at hUc
      exact .mutBorrow he₀ he₁ hle hp (ihc _ _ (hI.filterLe α) hUc) hwf
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ _ _ _
      exact .shrBorrow he₀ he₁ hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih B Α' hI hU
      exact .mutLoan he₀ he₁ hle (ih B Α' hI (he₀ ▸ hU).inv_mutLoan)
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih B Α' hI hU
      exact .shrLoan he₀ he₁ hle
        (ih B (insert β Α') (hI.insert_le LftLe.refl) (he₀ ▸ hU).inv_shrLoan.2)
  case resLoan =>
      intro _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hα hβ hp _ _ hwf _ ihc ihf B Α' hI hU
      obtain ⟨hUc, hUf⟩ := (he₀ ▸ hU).inv_resLoan
      rw [LftVar.toFree?_bind_free] at hUc
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ _ (hI.filterLe α) hUc) (ihf B Α' hI hUf) hwf
  case resBorrow =>
      intro _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hα hβ _ hf hwf ihp _ B Α' hI hU
      have hUp := (he₀ ▸ hU).inv_resBorrow
      rw [LftVar.toFree?_bind_free] at hUp
      exact .resBorrow he₀ he₁ hα hβ (ihp _ _ (hI.filterLe β) hUp) hf hwf
  case resLoanLeft =>
      intro Γ _ _ _ α _ _ _ _ _ he hpc hcf hs hce hf _ hwf ih B Α' hI hU
      obtain ⟨hUc, hUf⟩ := (he ▸ hU).inv_resLoan
      rw [LftVar.toFree?_bind_free] at hUc
      exact .resLoanLeft he hpc hcf (hS Γ _ _ _ _ _ hs (hI.filterLe α) hUc) hce hf
        (ih B Α' hI (Ty.Unc_m87D.mutLoan hUf)) hwf
  case resBorrowLeft =>
      intro _ _ _ _ _ _ _ _ he hd _ ih B Α' hI hU
      exact .resBorrowLeft he hd (ih B Α' hI (Ty.Unc_m87D.mutBorrow (he ▸ hU).inv_resBorrow))
  case resLoanRight =>
      intro _ _ _ _ _ _ _ _ _ he hd hpc hcf _ hwp hwc ih B Α' hI hU
      exact .resLoanRight he hd hpc hcf (ih B Α' hI hU) hwp hwc
  case resBorrowRight =>
      intro _ _ _ _ _ _ _ _ he _ hwf ih B Α' hI hU
      exact .resBorrowRight he (ih B Α' hI hU) hwf
  case shrLoanSubsumed =>
      intro Γ _ _ _ α _ _ _ he₀ he₁ hmem hle _ ih B Α' hI hU
      obtain ⟨hside, hUc⟩ := (he₀ ▸ hU).inv_shrLoan
      rw [LftVar.toFree?_bind_free] at hside
      rcases hI _ hmem with hdead | ⟨β', hmem', hle'⟩ | ⟨g, hg, hβg, hgd⟩
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hdead hle) (ih B Α' hI hUc)
      · exact .shrLoanSubsumed he₀ he₁ hmem' (LftLe.trans hle hle') (ih B Α' hI hUc)
      · rcases hside with hd | hnc
        · exact .shrLoanDeadLeft he₀ he₁ hd (ih B Α' hI hUc)
        · exact absurd ⟨g, hg, hle.trans hβg, hgd⟩ hnc
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih B Α' hI hU
      exact .box he₀ he₁ (ih B Α' hI (he₀ ▸ hU).inv_box)
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_tuple
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi B Α' hI (hUs _ (List.getElem_mem hi)))
  case bot =>
      intro Γ _ _ _ _ _ he₀ he₁ hf hc hwf B Α' hI hU
      subst he₀
      exact .bot rfl he₁ (hF Γ B _ Α' _ hf hI hU) hc hwf
  case mutBorrowDeadRight =>
      intro Γ _ _ _ _ _ _ he hdead hf hpc hc B Α' hI hU
      exact .mutBorrowDeadRight he hdead (hF Γ B _ Α' _ hf hI hU) hpc hc
  case shrBorrowDeadRight =>
      intro Γ _ _ _ _ _ he hdead hf hc B Α' hI hU
      exact .shrBorrowDeadRight he hdead (hF Γ B _ Α' _ hf hI hU) hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih B Α' hI hU
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih B Α' hI (he₀ ▸ hU).inv_mutLoan)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih B Α' hI hU
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih B Α' hI (he₀ ▸ hU).inv_shrLoan.2)
  case mutLoanRightForget =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hf ih B Α' hI hU
      subst he₀
      exact .mutLoanRightForget rfl he₁ (ih B Α' (hI.kill α) (hU.kill α)) hf.change_alpha_inside
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih B Α' hI hU
      subst he₀
      exact .mutLoanRight rfl he₁ (ih B Α' hI hU)
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih B Α' hI hU
      subst he₀
      exact .shrLoanRight rfl he₁ (ih B (insert α Α') (hI.insert_le LftLe.refl) hU)
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS _ _ _ _ _
      exact .adt he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hcompat hlenυ _ hwf ihυ B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_cons
      exact .cons he₀ he₁ hlenτ hcompat hlenυ
        (fun k hk => ihυ k hk B Α' hI (hUs _ (List.getElem_mem hk))) hwf
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ _
        ihυ B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_cons
      exact .consAdt harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ
        (fun k hk => ihυ k hk B Α' hI (hUs _ (List.getElem_mem hk)))
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ harity he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ hws
        hws' ihυ B Α' hI hU
      have hUf := (he₀ ▸ hU).inv_adtFields hd
      subst hτf
      exact .adtStruct harity he₀ he₁ hd hlenα hone hex hlenτ hcompat rfl hlenυ
        (fun k hk => ihυ k hk B Α' hI (hUf k hk)) hws hws'
  case adtStructAdt =>
      intro _ _ _ _ _ _ _ _ _ _ harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf _ hws₀
        ih B Α' hI hU
      have hUf := (he₀ ▸ hU).inv_adtFields hd
      exact .adtStructAdt harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf
        (fun k hk => ih k hk B Α' hI (hUf k hk)) hws₀
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ h _ _ _ _
      exact .fnPtr he₀ he₁ h
  case variants =>
      intro Γ _ _ _ _ _ _ _ _ he₀ he₁ hsub hincl hlen _ ih B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_variants
      exact .variants he₀ he₁ (hS Γ B _ Α' _ _ hsub hI hU) hincl hlen
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' B Α' hI
          (hUs υs (Variants.lookup_mem h.1) _ (List.getElem_mem hk)))
  case consVariants =>
      intro Γ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hlk hlenυ _ ih B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_cons
      exact .consVariants he₀ he₁ (hS Γ B _ Α' _ _ hsub hI hU) hlk hlenυ
        (fun k hk => ih k hk B Α' hI (hUs _ (List.getElem_mem hk)))
  case variantsAdt =>
      intro Γ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hd hex hlen _ ih B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_variants
      exact .variantsAdt he₀ he₁ (hS Γ B _ Α' _ _ hsub hI hU) hd hex hlen
        (fun n υs h k hk hk' => ih n υs h k hk hk' B Α' hI
          (hUs υs (Variants.lookup_mem h) _ (List.getElem_mem hk)))
  case adtVariants =>
      intro Γ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hd hone hex hlk hlen _ ih B Α' hI hU
      have hUf := (he₀ ▸ hU).inv_adtFields hd
      exact .adtVariants he₀ he₁ (hS Γ B _ Α' _ _ hsub hI hU) hd hone hex hlk hlen
        (fun k hk => ih k hk B Α' hI (hUf k hk))
  case variantsStruct =>
      intro Γ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hd hone hex hlen _ ih B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_variants
      exact .variantsStruct he₀ he₁ (hS Γ B _ Α' _ _ hsub hI hU) hd hone hex hlen
        (fun ws h k hk hk' => ih ws h k hk hk' B Α' hI
          (hUs ws (Variants.lookup_mem h) _ (List.getElem_mem hk)))
  case variantsCons =>
      intro Γ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hnone hlen _ ih B Α' hI hU
      have hUs := (he₀ ▸ hU).inv_variants
      exact .variantsCons he₀ he₁ (hS Γ B _ Α' _ _ hsub hI hU) hnone hlen
        (fun ws h k hk hk' => ih ws h k hk hk' B Α' hI
          (hUs ws (Variants.lookup_mem h) _ (List.getElem_mem hk)))
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- **H1a in the form of m81's residual obligation** (proved, from the two replay hypotheses): a
    derivation at the covering index `B` itself replays at **every** index when its source has no
    covered reader. -/
theorem SubtypeTF.replayAll_m87D {D : DeclCtx} {Δ : TyVarCtx} (hF : ForgetReplay_m87D D Δ)
    (hS : CoreReplay_m87D D Δ) {Γ : LftCtx} {B : LftSet} {v₀ v₁ : Ty}
    (h : SubtypeTF D Δ Γ B v₀ v₁) (hU : Ty.Unc_m87D D Γ B v₀) (Α' : LftSet) :
    SubtypeTF D Δ Γ Α' v₀ v₁ :=
  h.replay_m87D hF hS B Α' LftSet.IdxRel_m87D.ofCover hU

end BorrowCheck.BC

end
