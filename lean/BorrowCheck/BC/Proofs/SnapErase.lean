/-
  BorrowCheck.BC.Proofs.SnapErase — relational shared-loan erasure and its
  pullback along BC subtyping.

  `SnapErasure D Γ F x x'` erases from `x` some shared loans subsumed at the
  local index (starting from `F`), following the index flow of the `Subtype`
  rules: `filterLe` under the current of a mutable borrow, the promise of a
  reserved borrow and the current of a reserved loan; unchanged under box,
  tuple, mutable loan, constructor fields and if-then-else. It never enters the
  `∅`-indexed positions (promises of mutable borrows, futures of reserved
  borrows, shared borrows, bottom), nor the arguments of an ADT. A
  single-constructor ADT may be unfolded (as by Subtype-Adt-Struct), which is
  what makes `adt S [] [SL δ u32] ≤_F adt S [] [u32]` erasable.

  The judgement is non-deterministic and finitely derived: this replaces the
  fuel-indexed canonical erasure of the feasibility prototype, which fails on
  recursive structures.

  The main result is the pullback `Subtype.erasure_pullback`: an erasure of the
  target of a subtyping derivation lifts to an erasure of its source, the two
  erasures being related at the residual index. Its corollary
  `Subtype.rollback_view` is the snapshot-redesign lemma.
-/
module

public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.VarianceTransport
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.Tactics.SubstFree
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- `δ` is subsumed at the index `F`: the side condition of
    Subtype-SharedLoan-Subsumed, as a predicate. -/
def LftSubsumed (Γ : LftCtx) (F : LftSet) (δ : Option Lifetime) : Prop :=
  ∃ γ ∈ F, LftLe Γ δ γ

/-- `A` is covered by `F ∪ G` up to subsumption: every member of `A` lies below
    a member of `F` (erased on both sides) or of `G` (the residual index). -/
def LftCovers (Γ : LftCtx) (A F G : LftSet) : Prop :=
  ∀ a ∈ A, LftSubsumed Γ F a ∨ LftSubsumed Γ G a

/-- Shared-loan erasure `𝒟, Γ ⊢ x ⇝_F x'` (proof-only). -/
inductive SnapErasure (D : DeclCtx) (Γ : LftCtx) : LftSet → Ty → Ty → Prop where
  | refl : ∀ {F : LftSet} {x : Ty}, SnapErasure D Γ F x x
  | tuple : ∀ {F : LftSet} {xs xs' : List Ty} (hlen : xs.length = xs'.length),
      (∀ i (hi : i < xs.length), SnapErasure D Γ F xs[i] xs'[i]) →
      SnapErasure D Γ F (.tuple xs) (.tuple xs')
  | mutBorrow : ∀ {F : LftSet} {α : Option Lifetime} {p c c' : Ty},
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' →
      SnapErasure D Γ F (.mutBorrow α p c) (.mutBorrow α p c')
  | mutLoan : ∀ {F : LftSet} {α : Option Lifetime} {τ τ' : Ty},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.mutLoan α τ) (.mutLoan α τ')
  | shrLoanKeep : ∀ {F : LftSet} {δ : Option Lifetime} {τ τ' : Ty},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.shrLoan δ τ) (.shrLoan δ τ')
  | shrLoanDrop : ∀ {F : LftSet} {δ : Option Lifetime} {τ τ' : Ty},
      LftSubsumed Γ F δ →
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.shrLoan δ τ) τ'
  | resBorrow : ∀ {F : LftSet} {α β : Option Lifetime} {p p' f : Ty},
      SnapErasure D Γ (LftSet.filterLe Γ β F) p p' →
      SnapErasure D Γ F (.resBorrow α p β f) (.resBorrow α p' β f)
  | resLoan : ∀ {F : LftSet} {α β : Option Lifetime} {p c c' f f' : Ty},
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' →
      SnapErasure D Γ F f f' →
      SnapErasure D Γ F (.resLoan α p c β f) (.resLoan α p c' β f')
  | box : ∀ {F : LftSet} {τ τ' : Ty},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.box τ) (.box τ')
  | unfold : ∀ {F : LftSet} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs υs : List Ty},
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      αs.length = T_d.lifetimes.length →
      (hlen : (T_d.fieldTypes 0 αs τs).length = υs.length) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SnapErasure D Γ F (T_d.fieldTypes 0 αs τs)[k] υs[k]) →
      SnapErasure D Γ F (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs υs)
  | cons : ∀ {F : LftSet} {T : String} {n : Nat} {τs υs υs' : List Ty}
      (hlen : υs.length = υs'.length),
      (∀ k (hk : k < υs.length), SnapErasure D Γ F υs[k] υs'[k]) →
      SnapErasure D Γ F (.cons T n τs υs) (.cons T n τs υs')
  | ifThenElse : ∀ {F : LftSet} {s : SymbolicId} {τ₀ τ₁ τ₀' τ₁' : Ty},
      SnapErasure D Γ F τ₀ τ₀' →
      SnapErasure D Γ F τ₁ τ₁' →
      SnapErasure D Γ F (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ₀' τ₁')
  | variants : ∀ {F : LftSet} {T : String} {τs : List Ty} {V V' : List (Option (List Ty))},
      V.length = V'.length → (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) →
        (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), SnapErasure D Γ F υs[k] υs'[k]) →
      SnapErasure D Γ F (.variants T τs V) (.variants T τs V')

namespace SnapErasure

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **Soundness**: an erasure of a well-formed value is a subtyping at the erased index.
    The well-formedness gives the premises of the rebuilt rules on the unchanged
    annotations, and of Subtype-Adt-Struct at the unfolded ADTs. -/
theorem sound (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Ty}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) :
    Subtype D Δ Γ F x x' := by
  revert hw
  induction h with
  | refl => exact fun _ => .refl
  | tuple hlen _ ih =>
      intro hw
      have hws := Ty.WellFormed.tuple_iff.mp hw
      exact .tuple rfl rfl hlen (fun i hi => ih i hi (hws _ (List.getElem_mem hi)))
  | mutBorrow _ ih =>
      intro hw
      have hr := Ty.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (.refl) (.refl) (ih hr.2.2.1)
  | mutLoan _ ih =>
      intro hw
      exact .mutLoan rfl rfl (.refl) (ih (Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoanKeep _ ih =>
      intro hw
      exact .shrLoan rfl rfl (.refl)
        ((ih (Ty.WellFormed.shrLoan_iff.mp hw).1).mono_alpha Finset.subset_union_left)
  | shrLoanDrop hs _ ih =>
      intro hw
      obtain ⟨γ, hγ, hle⟩ := hs
      exact .shrLoanSubsumedOld rfl rfl (by decide) hγ hle (ih (Ty.WellFormed.shrLoan_iff.mp hw).1)
  | resBorrow _ ih =>
      intro hw
      have hr := Ty.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (.refl) (.refl) (ih hr.2.1) (.refl)
  | resLoan _ _ ihc ihf =>
      intro hw
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl rfl (.refl) (.refl) (.refl) (ihc hwc) (ihf hwf)
  | box _ ih =>
      intro hw
      exact .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hw))
  | unfold hd hone hex hlenα hlen _ ih =>
      intro hw
      obtain ⟨⟨T_d', hd', -, harity⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hw
      exact .adtStructOld rfl rfl hd hlenα hone rfl (fun _ _ => .refl) rfl hlen
        (fun k hk => ih k hk (hfw k hk)) harity.symm hex
  | cons hlen _ ih =>
      intro hw
      have hr := Ty.WellFormed.cons_iff.mp hw
      exact .cons rfl rfl rfl (fun _ _ => .refl)
        hlen (fun k hk => ih k hk (hr.2.2 _ (List.getElem_mem hk)))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw₀) (ih₁ hw₁)
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro hw
      obtain ⟨-, ⟨T_d, hd, hτ, hctors, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
      exact .variants rfl rfl hd rfl hτ.symm (fun _ _ => .refl) hV (hV.symm.trans hctors.symm)
        (fun n hn h' => hn ((hnone n).mpr h')) (fun n υs υs' h => hlen n υs υs' h.1 h.2)
        (fun n υs υs' h k hk hk' =>
          ih n υs υs' h.1 h.2 k hk hk' (hw.variants_inv.2 n υs h.1 k hk))
        rfl (fun n υs' h => absurd ((hnone n).mp h.1) (by simp [h.2]))
        (fun n υs' h => absurd ((hnone n).mp h.1) (by simp [h.2]))

/-- An erasure of a well-formed value is below it, at any context and index. The
    well-formedness gives the premises of Subtype-Cons-Adt at the folded ADTs (`unfold`). -/
theorem le (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Ty}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) :
    ∀ (Γ' : LftCtx) (G : LftSet), Subtype D Δ Γ' G x' x := by
  revert hw
  induction h with
  | refl => exact fun _ _ _ => .refl
  | tuple hlen _ ih =>
      intro hw
      have hws := Ty.WellFormed.tuple_iff.mp hw
      exact fun Γ' G => .tuple rfl rfl hlen.symm
        (fun i hi => ih i (by omega) (hws _ (List.getElem_mem (by omega))) Γ' G)
  | mutBorrow _ ih =>
      intro hw
      have hwc := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
      exact fun Γ' G => .mutBorrow rfl rfl (.refl) (.refl) (ih hwc Γ' _)
  | mutLoan _ ih =>
      intro hw
      exact fun Γ' G => .mutLoan rfl rfl (.refl) (ih (Ty.WellFormed.mutLoan_iff.mp hw).1 Γ' G)
  | shrLoanKeep _ ih =>
      intro hw
      exact fun Γ' G => .shrLoan rfl rfl (.refl)
        (ih (Ty.WellFormed.shrLoan_iff.mp hw).1 Γ' _)
  | shrLoanDrop _ _ ih =>
      intro hw
      exact fun Γ' G => .shrLoanRightOld rfl rfl (ih (Ty.WellFormed.shrLoan_iff.mp hw).1 Γ' _)
  | resBorrow _ ih =>
      intro hw
      have hwp := (Ty.WellFormed.resBorrow_iff.mp hw).2.1
      exact fun Γ' G => .resBorrow rfl rfl (.refl) (.refl) (ih hwp Γ' _) (.refl)
  | resLoan _ _ ihc ihf =>
      intro hw
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      exact fun Γ' G =>
        .resLoan rfl rfl (.refl) (.refl) (.refl) (ihc hwc Γ' _) (ihf hwf Γ' G)
  | box _ ih =>
      intro hw
      exact fun Γ' G => .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hw) Γ' G)
  | unfold hd hone hex hlenα hlen _ ih =>
      intro hw
      obtain ⟨⟨T_d', hd', -, harity⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hw
      exact fun Γ' G => .consAdtOld rfl rfl hd hlenα rfl (fun _ _ => .refl)
        (by omega) rfl hlen.symm (fun k hk => ih k (by omega) (hfw k (by omega)) Γ' G)
        harity.symm hex
  | cons hlen _ ih =>
      intro hw
      have hws := (Ty.WellFormed.cons_iff.mp hw).2.2
      exact fun Γ' G => .cons rfl rfl rfl (fun _ _ => .refl) hlen.symm
        (fun k hk => ih k (by omega) (hws _ (List.getElem_mem (by omega))) Γ' G)
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      exact fun Γ' G => .ifThenElse rfl rfl (ih₀ hw₀ Γ' G) (ih₁ hw₁ Γ' G)
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro hw Γ' G
      obtain ⟨-, ⟨T_d, hd, hτ, hctors, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
      exact .variants rfl rfl hd rfl hτ.symm (fun _ _ => .refl) hV.symm hctors.symm
        (fun n hn h' => hn ((hnone n).mp h')) (fun n υs' υs h => (hlen n υs υs' h.2 h.1).symm)
        (fun n υs' υs h k hk' hk =>
          ih n υs υs' h.2 h.1 k hk hk' (hw.variants_inv.2 n υs h.2 k hk) Γ' G)
        rfl (fun n υs h => absurd ((hnone n).mpr h.1) (by simp [h.2]))
        (fun n υs h => absurd ((hnone n).mpr h.1) (by simp [h.2]))

/-- An erasure of a well-formed value is a shared subtype of it, at any context. -/
theorem shared (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Ty}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) :
    ∀ Γ' : LftCtx, SharedSubtype D Δ Γ' x' x := by
  revert hw
  induction h with
  | refl => exact fun _ _ => .refl
  | tuple hlen _ ih =>
      intro hw
      have hws := Ty.WellFormed.tuple_iff.mp hw
      exact fun Γ' => .tuple rfl rfl hlen.symm
        (fun i hi => ih i (by omega) (hws _ (List.getElem_mem (by omega))) Γ')
  | mutBorrow _ ih =>
      intro hw
      have hwc := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
      exact fun Γ' => .mutBorrow rfl rfl (.refl) (.refl) (ih hwc Γ').of_empty_alpha
  | mutLoan _ ih =>
      intro hw
      exact fun Γ' => .mutLoan rfl rfl (.refl) (ih (Ty.WellFormed.mutLoan_iff.mp hw).1 Γ')
  | shrLoanKeep _ ih =>
      intro hw
      exact fun Γ' => SubtypeM.shrLoan_shared (ih (Ty.WellFormed.shrLoan_iff.mp hw).1 Γ')
  | shrLoanDrop _ _ ih =>
      intro hw
      exact fun Γ' => .shrLoanRightOld rfl rfl (ih (Ty.WellFormed.shrLoan_iff.mp hw).1
          Γ').of_empty_alpha
  | resBorrow _ ih =>
      intro hw
      have hwp := (Ty.WellFormed.resBorrow_iff.mp hw).2.1
      exact fun Γ' => .resBorrow rfl rfl (.refl) (.refl) (ih hwp Γ').of_empty_alpha
        (.refl)
  | resLoan _ _ ihc ihf =>
      intro hw
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      exact fun Γ' =>
        .resLoan rfl rfl (.refl) (.refl) (.refl) (ihc hwc Γ').of_empty_alpha
          (ihf hwf Γ')
  | box _ ih =>
      intro hw
      exact fun Γ' => .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hw) Γ')
  | unfold hd hone hex hlenα hlen _ ih =>
      intro hw
      obtain ⟨⟨T_d', hd', -, harity⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hw
      exact fun Γ' => .consAdtOld rfl rfl hd hlenα rfl (fun _ _ => .refl)
        (by omega) rfl hlen.symm (fun k hk => ih k (by omega) (hfw k (by omega)) Γ')
        harity.symm hex
  | cons hlen _ ih =>
      intro hw
      have hws := (Ty.WellFormed.cons_iff.mp hw).2.2
      exact fun Γ' => .cons rfl rfl rfl (fun _ _ => .refl) hlen.symm
        (fun k hk => ih k (by omega) (hws _ (List.getElem_mem (by omega))) Γ')
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      exact fun Γ' => .ifThenElse rfl rfl (ih₀ hw₀ Γ') (ih₁ hw₁ Γ')
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro hw Γ'
      obtain ⟨-, ⟨T_d, hd, hτ, hctors, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
      exact .variants rfl rfl hd rfl hτ.symm (fun _ _ => .refl) hV.symm hctors.symm
        (fun n hn h' => hn ((hnone n).mp h')) (fun n υs' υs h => (hlen n υs υs' h.2 h.1).symm)
        (fun n υs' υs h k hk' hk =>
          ih n υs υs' h.2 h.1 k hk hk' (hw.variants_inv.2 n υs h.2 k hk) Γ')
        rfl (fun n υs h => absurd ((hnone n).mpr h.1) (by simp [h.2]))
        (fun n υs h => absurd ((hnone n).mpr h.1) (by simp [h.2]))

/-- An erasure of a well-formed value is compatible with it. -/
theorem compat (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Ty}
    (h : SnapErasure D Γ F x x') (hx : x.WellFormed D Δ) : Compat D x x' :=
  (h.sound hD hx).toCompat hD hx

/-- An erasure keeps the shape. -/
theorem toShape {Γ : LftCtx} {F : LftSet} {x x' : Ty} (h : SnapErasure D Γ F x x') :
    x.shape = x'.shape := by
  induction h with
  | refl => rfl
  | tuple hlen _ ih =>
      simp only [Ty.shape]
      congr 1
      exact List.ext_getElem (by simpa using hlen) fun i hi _ => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi)
  | mutBorrow _ ih => simp only [Ty.shape, ih]
  | mutLoan _ ih => simp only [Ty.shape, ih]
  | shrLoanKeep _ ih => simp only [Ty.shape, ih]
  | shrLoanDrop _ _ ih => simp only [Ty.shape, ih]
  | resBorrow _ ih => simp only [Ty.shape, ih]
  | resLoan _ _ ihc _ => simp only [Ty.shape, ihc]
  | box _ ih => simp only [Ty.shape, ih]
  | unfold => simp only [Ty.shape]
  | cons => simp only [Ty.shape]
  | ifThenElse _ _ ih₀ _ => simp only [Ty.shape, ih₀]
  | variants => simp only [Ty.shape]

private theorem fieldTypes_LC (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} (hd : D.HasTypeDecl T T_d)
    (hτ : Tys.ClosedIn [] τs) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length), (T_d.fieldTypes n αs τs)[k].ClosedIn [] := by
  intro k hk
  have hk' : k < (T_d.ctor n).types.length := by
    simpa [TypeDecl.fieldTypes_eq_substDecl] using hk
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD.typeDecl hd).2.1.types hmem k hk'
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
  exact Ty.LC_substDecl _ [] (αs.map LftVar.ofOpt) τs hfield.closed
    (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hτ

/-- An erasure keeps a value locally closed. -/
theorem lc (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Ty}
    (h : SnapErasure D Γ F x x') : x.ClosedIn [] → x'.ClosedIn [] := by
  induction h with
  | refl => exact id
  | tuple hlen _ ih =>
      intro hx
      simp only [Ty.ClosedIn, Tys.LC_iff] at hx ⊢
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ih i (by omega) (hx _ (List.getElem_mem _))
  | mutBorrow _ ih => exact fun hx => ⟨hx.1, hx.2.1, ih hx.2.2⟩
  | mutLoan _ ih => exact fun hx => ⟨hx.1, ih hx.2⟩
  | shrLoanKeep _ ih => exact fun hx => ⟨hx.1, ih hx.2⟩
  | shrLoanDrop _ _ ih => exact fun hx => ih hx.2
  | resBorrow _ ih => exact fun hx => ⟨hx.1, ih hx.2.1, hx.2.2⟩
  | resLoan _ _ ihc ihf =>
      exact fun hx => ⟨hx.1, hx.2.1, ihc hx.2.2.1, hx.2.2.2.1, ihf hx.2.2.2.2⟩
  | box _ ih => exact ih
  | unfold hd _ _ _ hlen _ ih =>
      intro hx
      refine ⟨hx.2, ?_⟩
      rw [Tys.LC_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (fieldTypes_LC hD hd hx.2 k (by omega))
  | cons hlen _ ih =>
      intro hx
      refine ⟨hx.1, ?_⟩
      have hυ := Tys.LC_iff.mp hx.2
      rw [Tys.LC_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (hυ _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ => exact fun hx => ⟨ih₀ hx.1, ih₁ hx.2⟩
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro hx
      refine ⟨hx.1, Variants.LC_iff.mpr fun υs' hυs' υ' hυ' => ?_⟩
      obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
      obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp
        (fun e => by simp [(hnone n).mp e] at hn')
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ'
      have hl := hlen n υs υs' hn hn'
      exact ih n υs υs' hn hn' k (by omega) hk'
        (Variants.LC_iff.mp hx.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem _))

/-- An erasure keeps a value closed outside its layout annotations. -/
theorem lcv (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Ty}
    (h : SnapErasure D Γ F x x') : x.LCv [] → x'.LCv [] := by
  induction h with
  | refl => exact id
  | tuple hlen _ ih =>
      intro hx
      simp only [Ty.LCv, Tys.LCv_iff] at hx ⊢
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ih i (by omega) (hx _ (List.getElem_mem _))
  | mutBorrow _ ih => exact fun hx => ⟨hx.1, hx.2.1, ih hx.2.2⟩
  | mutLoan _ ih => exact fun hx => ⟨hx.1, ih hx.2⟩
  | shrLoanKeep _ ih => exact fun hx => ⟨hx.1, ih hx.2⟩
  | shrLoanDrop _ _ ih => exact fun hx => ih hx.2
  | resBorrow _ ih => exact fun hx => ⟨hx.1, ih hx.2.1, hx.2.2⟩
  | resLoan _ _ ihc ihf =>
      exact fun hx => ⟨hx.1, hx.2.1, ihc hx.2.2.1, hx.2.2.2.1, ihf hx.2.2.2.2⟩
  | box _ ih => exact ih
  | unfold hd _ _ _ hlen _ ih =>
      intro hx
      simp only [Ty.LCv]
      rw [Tys.LCv_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (TypeDecl.fieldTypes_LCv hD hd hx.2 k (by omega))
  | cons hlen _ ih =>
      intro hx
      have hυ := Tys.LCv_iff.mp hx
      simp only [Ty.LCv]
      rw [Tys.LCv_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (hυ _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ => exact fun hx => ⟨ih₀ hx.1, ih₁ hx.2⟩
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro hx
      simp only [Ty.LCv, Variants.LCv_iff] at hx ⊢
      intro υs' hυs' υ' hυ'
      obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
      obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp
        (fun e => by simp [(hnone n).mp e] at hn')
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ'
      have hl := hlen n υs υs' hn hn'
      exact ih n υs υs' hn hn' k (by omega) hk' (hx υs (Variants.lookup_mem hn) _
          (List.getElem_mem _))

/-- An erasure of a well-formed value is well formed. -/
theorem wellFormed (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Ty}
    (h : SnapErasure D Γ F x x') (hx : x.WellFormed D Δ) : x'.WellFormed D Δ :=
  (h.sound hD hx).wf_fwd hD hx

/-! ### Index helpers -/

/-- A finite family of existentials yields a list of witnesses. -/
theorem exists_list {n : Nat} {P : Nat → Ty → Prop} (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List Ty, ys.length = n ∧ ∀ i (hi : i < ys.length), P i ys[i] := by
  refine ⟨List.ofFn (fun i : Fin n => Classical.choose (h i i.2)), by simp, ?_⟩
  intro i hi
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i (by simpa using hi))

/-- A family of existentials over the fields of the variants of a set of variants yields a
    set of variants of witnesses. -/
theorem exists_variants {P : Nat → Nat → Ty → Prop} :
    ∀ {V : List (Option (List Ty))},
    (∀ n υs, Variants.lookup V n = some υs → ∀ k, k < υs.length → ∃ y, P n k y) →
    ∃ W : List (Option (List Ty)), W.length = V.length ∧
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup W n = none) ∧
      ∀ n υs ws, Variants.lookup V n = some υs → Variants.lookup W n = some ws →
        ws.length = υs.length ∧ ∀ k (hk : k < ws.length), P n k ws[k] := by
  intro V
  induction V generalizing P with
  | nil =>
      intro _
      exact ⟨[], rfl, fun n => by simp [Variants.lookup], fun n υs ws h => by
        simp [Variants.lookup] at h⟩
  | cons o V ih =>
      intro h
      obtain ⟨W, hW, hnone, hP⟩ := ih (P := fun n k y => P (n + 1) k y)
        (fun n υs hn k hk => h (n + 1) υs (by simpa [Variants.lookup] using hn) k hk)
      cases o with
      | none =>
          refine ⟨none :: W, by simp [hW], fun n => ?_, fun n υs ws h₁ h₂ => ?_⟩
          · cases n with
            | zero => simp [Variants.lookup]
            | succ n => simpa [Variants.lookup] using hnone n
          · cases n with
            | zero => simp [Variants.lookup] at h₁
            | succ n =>
                exact hP n υs ws (by simpa [Variants.lookup] using h₁)
                  (by simpa [Variants.lookup] using h₂)
      | some υs₀ =>
          obtain ⟨ys, hys, hPy⟩ := exists_list (n := υs₀.length) (P := fun k y => P 0 k y)
            (fun k hk => h 0 υs₀ (by simp [Variants.lookup]) k hk)
          refine ⟨some ys :: W, by simp [hW], fun n => ?_, fun n υs ws h₁ h₂ => ?_⟩
          · cases n with
            | zero => simp [Variants.lookup]
            | succ n => simpa [Variants.lookup] using hnone n
          · cases n with
            | zero =>
                simp only [Variants.lookup, List.getElem?_cons_zero, Option.join_some,
                  Option.some.injEq] at h₁ h₂
                subst h₁ h₂
                exact ⟨hys, hPy⟩
            | succ n =>
                exact hP n υs ws (by simpa [Variants.lookup] using h₁)
                  (by simpa [Variants.lookup] using h₂)

/-- Filtering below a longer lifetime preserves subsumption. -/
theorem filterLe_subsumed {Γ : LftCtx} {μ₁ μ₂ : Option Lifetime} {F₁ F₂ : LftSet}
    (hμ : LftLe Γ μ₁ μ₂) (h : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) :
    ∀ a ∈ LftSet.filterLe Γ μ₁ F₁, LftSubsumed Γ (LftSet.filterLe Γ μ₂ F₂) a := by
  intro a ha
  obtain ⟨hv, hle, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
  obtain ⟨c, hc, hbc⟩ := h b hb
  exact ⟨a, LftSet.mem_filterLe.mpr ⟨hv, .trans hle hμ, c, hc, .trans hab hbc⟩, .refl⟩

theorem subsumed_self {Γ : LftCtx} {F : LftSet} : ∀ a ∈ F, LftSubsumed Γ F a :=
  fun a ha => ⟨a, ha, .refl⟩

end SnapErasure

theorem LftCovers.filterLe {Γ : LftCtx} {A F G : LftSet} (μ : Option Lifetime)
    (h : LftCovers Γ A F G) :
    LftCovers Γ (LftSet.filterLe Γ μ A) (LftSet.filterLe Γ μ F)
      (LftSet.filterLe Γ μ G) := by
  intro a ha
  obtain ⟨hv, hle, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
  rcases h b hb with ⟨c, hc, hbc⟩ | ⟨c, hc, hbc⟩
  · exact Or.inl ⟨a, LftSet.mem_filterLe.mpr ⟨hv, hle, c, hc, .trans hab hbc⟩, .refl⟩
  · exact Or.inr ⟨a, LftSet.mem_filterLe.mpr ⟨hv, hle, c, hc, .trans hab hbc⟩, .refl⟩

theorem LftCovers.insert_keep {Γ : LftCtx} {A F G : LftSet} (β : Option Lifetime)
    (h : LftCovers Γ A F G) : LftCovers Γ (insert β A) F (insert β G) := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Or.inr ⟨a, Finset.mem_insert_self _ _, .refl⟩
  · rcases h a ha with hF | ⟨c, hc, hac⟩
    · exact Or.inl hF
    · exact Or.inr ⟨c, Finset.mem_insert_of_mem hc, hac⟩

theorem LftCovers.insert_drop {Γ : LftCtx} {A F G : LftSet} {β : Option Lifetime}
    (hβ : LftSubsumed Γ F β) (h : LftCovers Γ A F G) : LftCovers Γ (insert β A) F G := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Or.inl hβ
  · exact h a ha

theorem LftCovers.empty {Γ : LftCtx} {F G : LftSet} : LftCovers Γ ∅ F G := by
  intro a ha
  simp at ha

theorem LftCovers.kill {Γ : LftCtx} {A F G : LftSet} (α : Option Lifetime)
    (h : LftCovers Γ A F G) : LftCovers (Γ.killOpt α) A F G := by
  intro a ha
  rcases h a ha with ⟨c, hc, hac⟩ | ⟨c, hc, hac⟩
  · exact Or.inl ⟨c, hc, hac.kill_mono α⟩
  · exact Or.inr ⟨c, hc, hac.kill_mono α⟩

theorem LftLe.kill_live_inv {Γ : LftCtx} {α a b : Option Lifetime}
    (h : LftLe (Γ.killOpt α) a b) (hlive : LftLiveOpt (Γ.killOpt α) a) : LftLe Γ a b := by
  rcases α with _ | α
  · exact h
  · exact h.killSet_live_inv hlive

theorem LftLiveOpt.of_kill {Γ : LftCtx} {α a : Option Lifetime}
    (h : LftLiveOpt (Γ.killOpt α) a) : LftLiveOpt Γ a := by
  rcases a with _ | a
  · exact h.elim
  · rcases α with _ | α
    · exact h
    · exact (LftLive.kill_some_iff.mp h).1

/-- A lifetime live in `Γ` and not dead in `Γ'` is live in `Γ'`. -/
theorem LftLiveOpt.of_not_dead_of_live {Γ Γ' : LftCtx} {a : Option Lifetime}
    (_hla : LftLiveOpt Γ a) (hd : ¬ LftDead Γ' a) : LftLiveOpt Γ' a := by
  by_contra hn
  exact hd (LftDead.of_not_liveNonempty hn)

/-- `LftLe.kill_live_inv` for a source that is not dead in the killed context. -/
theorem LftLe.kill_not_dead_inv {Γ : LftCtx} {α a b : Option Lifetime}
    (h : LftLe (Γ.killOpt α) a b) (hd : ¬ LftDead (Γ.killOpt α) a) : LftLe Γ a b := by
  rcases a with _ | a
  · exact (hd (.emptyDead rfl)).elim
  · exact h.kill_live_inv (by_contra fun hn => hd (.dead rfl hn))

namespace SnapErasure

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ### Monotonicity in the erased index -/

/-- Erasing at `F₁` is erasing at any `F₂` subsuming `F₁`, with the same result. -/
theorem mono {Γ : LftCtx} {F₁ : LftSet} {x y : Ty} (h : SnapErasure D Γ F₁ x y) :
    ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ F₂ a) → SnapErasure D Γ F₂ x y := by
  induction h with
  | refl => exact fun _ => .refl
  | tuple hlen _ ih => exact fun hF => .tuple hlen (fun i hi => ih i hi hF)
  | mutBorrow _ ih => exact fun hF => .mutBorrow (ih (filterLe_subsumed (.refl) hF))
  | mutLoan _ ih => exact fun hF => .mutLoan (ih hF)
  | shrLoanKeep _ ih => exact fun hF => .shrLoanKeep (ih hF)
  | shrLoanDrop hs _ ih =>
      intro F₂ hF
      obtain ⟨γ, hγ, hle⟩ := hs
      obtain ⟨c, hc, hγc⟩ := hF γ hγ
      exact .shrLoanDrop ⟨c, hc, .trans hle hγc⟩ (ih hF)
  | resBorrow _ ih => exact fun hF => .resBorrow (ih (filterLe_subsumed (.refl) hF))
  | resLoan _ _ ihc ihf =>
      exact fun hF => .resLoan (ihc (filterLe_subsumed (.refl) hF)) (ihf hF)
  | box _ ih => exact fun hF => .box (ih hF)
  | unfold hd hone hex hlenα hlen _ ih =>
      exact fun hF => .unfold hd hone hex hlenα hlen (fun k hk => ih k hk hF)
  | cons hlen _ ih => exact fun hF => .cons hlen (fun k hk => ih k hk hF)
  | ifThenElse _ _ ih₀ ih₁ => exact fun hF => .ifThenElse (ih₀ hF) (ih₁ hF)
  | variants hV hnone hlen _ ih =>
      exact fun hF => .variants hV hnone hlen
        (fun n υs υs' h h' k hk hk' => ih n υs υs' h h' k hk hk' hF)

/-- Lifting an erasure below a shorter lifetime to a longer one. -/
theorem lift {Γ : LftCtx} {F : LftSet} {μ₁ μ₂ : Option Lifetime} {x y : Ty}
    (hμ : LftLe Γ μ₁ μ₂) (h : SnapErasure D Γ (LftSet.filterLe Γ μ₁ F) x y) :
    SnapErasure D Γ (LftSet.filterLe Γ μ₂ F) x y :=
  h.mono (filterLe_subsumed hμ subsumed_self)

/-- Enlarging the erased index. -/
theorem union_left {Γ : LftCtx} {F G : LftSet} {x y : Ty} (h : SnapErasure D Γ F x y) :
    SnapErasure D Γ (F ∪ G) x y :=
  h.mono fun a ha => ⟨a, Finset.mem_union_left _ ha, .refl⟩

/-- Enlarging the erased index. -/
theorem union_right {Γ : LftCtx} {F G : LftSet} {x y : Ty} (h : SnapErasure D Γ G x y) :
    SnapErasure D Γ (F ∪ G) x y :=
  h.mono fun a ha => ⟨a, Finset.mem_union_right _ ha, .refl⟩

private theorem filterLe_union {Γ : LftCtx} {μ : Option Lifetime} {F G : LftSet} {x y : Ty}
    (h : SnapErasure D Γ (LftSet.filterLe Γ μ F ∪ LftSet.filterLe Γ μ G) x y) :
    SnapErasure D Γ (LftSet.filterLe Γ μ (F ∪ G)) x y := by
  refine h.mono fun a ha => ⟨a, ?_, .refl⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · exact LftSet.filterLe_mono Finset.subset_union_left ha
  · exact LftSet.filterLe_mono Finset.subset_union_right ha

/-! ### Inversion on the head of the erased value -/

theorem inv_lit {Γ : LftCtx} {F : LftSet} {t : Literal.Ty} {y : Ty}
    (h : SnapErasure D Γ F (.lit t) y) : y = .lit t := by
  cases h with
  | refl => rfl

theorem inv_fnPtr {Γ : LftCtx} {F : LftSet} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ y : Ty}
    (h : SnapErasure D Γ F (.fnPtr n C τs τ) y) : y = .fnPtr n C τs τ := by
  cases h with
  | refl => rfl

theorem inv_symbolic {Γ : LftCtx} {F : LftSet} {s : SymbolicId} {t : Literal.Ty} {y : Ty}
    (h : SnapErasure D Γ F (.symbolic s t) y) : y = .symbolic s t := by
  cases h with
  | refl => rfl

theorem inv_shrBorrow {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {τ y : Ty}
    (h : SnapErasure D Γ F (.shrBorrow α τ) y) : y = .shrBorrow α τ := by
  generalize hx : (Ty.shrBorrow α τ) = x at h
  cases h with
  | refl => rfl
  | _ => simp only [reduceCtorEq] at hx

theorem inv_bot {Γ : LftCtx} {F : LftSet} {τ y : Ty}
    (h : SnapErasure D Γ F (.bot τ) y) : y = .bot τ := by
  cases h with
  | refl => rfl

theorem inv_mutBorrow {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {p c y : Ty}
    (h : SnapErasure D Γ F (.mutBorrow α p c) y) :
    ∃ c', y = .mutBorrow α p c' ∧ SnapErasure D Γ (LftSet.filterLe Γ α F) c c' := by
  generalize hx : (Ty.mutBorrow α p c) = x at h
  cases h with
  | refl => subst hx; exact ⟨c, rfl, .refl⟩
  | mutBorrow h =>
    injection hx
    subst_free
    exact ⟨_, rfl, h⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_mutLoan {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {τ y : Ty}
    (h : SnapErasure D Γ F (.mutLoan α τ) y) :
    ∃ τ', y = .mutLoan α τ' ∧ SnapErasure D Γ F τ τ' := by
  generalize hx : (Ty.mutLoan α τ) = x at h
  cases h with
  | refl => subst hx; exact ⟨τ, rfl, .refl⟩
  | mutLoan h =>
    injection hx
    subst_free
    exact ⟨_, rfl, h⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_box {Γ : LftCtx} {F : LftSet} {τ y : Ty}
    (h : SnapErasure D Γ F (.box τ) y) : ∃ τ', y = .box τ' ∧ SnapErasure D Γ F τ τ' := by
  cases h with
  | refl => exact ⟨τ, rfl, .refl⟩
  | box h => exact ⟨_, rfl, h⟩

theorem inv_shrLoan {Γ : LftCtx} {F : LftSet} {δ : Option Lifetime} {τ y : Ty}
    (h : SnapErasure D Γ F (.shrLoan δ τ) y) :
    (∃ τ', y = .shrLoan δ τ' ∧ SnapErasure D Γ F τ τ') ∨
      (LftSubsumed Γ F δ ∧ SnapErasure D Γ F τ y) := by
  generalize hx : (Ty.shrLoan δ τ) = x at h
  cases h with
  | refl => subst hx; exact Or.inl ⟨τ, rfl, .refl⟩
  | shrLoanKeep h =>
    injection hx
    subst_free
    exact Or.inl ⟨_, rfl, h⟩
  | shrLoanDrop hs h =>
    injection hx
    subst_free
    exact Or.inr ⟨hs, h⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_resBorrow {Γ : LftCtx} {F : LftSet} {α β : Option Lifetime} {p f y : Ty}
    (h : SnapErasure D Γ F (.resBorrow α p β f) y) :
    ∃ p', y = .resBorrow α p' β f ∧ SnapErasure D Γ (LftSet.filterLe Γ β F) p p' := by
  generalize hx : (Ty.resBorrow α p β f) = x at h
  cases h with
  | refl => subst hx; exact ⟨p, rfl, .refl⟩
  | resBorrow h =>
    injection hx
    subst_free
    exact ⟨_, rfl, h⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_resLoan {Γ : LftCtx} {F : LftSet} {α β : Option Lifetime} {p c f y : Ty}
    (h : SnapErasure D Γ F (.resLoan α p c β f) y) :
    ∃ c' f', y = .resLoan α p c' β f' ∧
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' ∧ SnapErasure D Γ F f f' := by
  generalize hx : (Ty.resLoan α p c β f) = x at h
  cases h with
  | refl => subst hx; exact ⟨c, f, rfl, .refl, .refl⟩
  | resLoan hc hf =>
    injection hx
    subst_free
    exact ⟨_, _, rfl, hc, hf⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_ifThenElse {Γ : LftCtx} {F : LftSet} {s : SymbolicId} {τ₀ τ₁ y : Ty}
    (h : SnapErasure D Γ F (.ifThenElse s τ₀ τ₁) y) :
    ∃ τ₀' τ₁', y = .ifThenElse s τ₀' τ₁' ∧
      SnapErasure D Γ F τ₀ τ₀' ∧ SnapErasure D Γ F τ₁ τ₁' := by
  cases h with
  | refl => exact ⟨τ₀, τ₁, rfl, .refl, .refl⟩
  | ifThenElse h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

theorem inv_tuple {Γ : LftCtx} {F : LftSet} {xs : List Ty} {y : Ty}
    (h : SnapErasure D Γ F (.tuple xs) y) :
    ∃ xs', y = .tuple xs' ∧ ∃ hlen : xs.length = xs'.length,
      ∀ i (hi : i < xs.length), SnapErasure D Γ F xs[i] xs'[i] := by
  cases h with
  | refl => exact ⟨xs, rfl, rfl, fun _ _ => .refl⟩
  | tuple hlen h => exact ⟨_, rfl, hlen, h⟩

theorem inv_cons {Γ : LftCtx} {F : LftSet} {T : String} {n : Nat} {τs υs : List Ty}
    {y : Ty} (h : SnapErasure D Γ F (.cons T n τs υs) y) :
    ∃ υs', y = .cons T n τs υs' ∧ ∃ hlen : υs.length = υs'.length,
      ∀ k (hk : k < υs.length), SnapErasure D Γ F υs[k] υs'[k] := by
  cases h with
  | refl => exact ⟨υs, rfl, rfl, fun _ _ => .refl⟩
  | cons hlen h => exact ⟨_, rfl, hlen, h⟩

theorem inv_variants {Γ : LftCtx} {F : LftSet} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {y : Ty} (h : SnapErasure D Γ F (.variants T τs V) y) :
    ∃ V', y = .variants T τs V' ∧ V.length = V'.length ∧
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) ∧
      (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        υs.length = υs'.length) ∧
      (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), SnapErasure D Γ F υs[k] υs'[k]) := by
  cases h with
  | refl =>
      refine ⟨V, rfl, rfl, fun _ => Iff.rfl, fun n υs υs' h h' => ?_, fun n υs υs' h h' k _ _ => ?_⟩
      · obtain rfl := Option.some.inj (h.symm.trans h')
        rfl
      · obtain rfl := Option.some.inj (h.symm.trans h')
        exact .refl
  | variants hV hnone hlen h => exact ⟨_, rfl, hV, hnone, hlen, h⟩

theorem inv_adt {Γ : LftCtx} {F : LftSet} {T : String} {αs : List (Option Lifetime)}
    {τs : List Ty} {y : Ty} (h : SnapErasure D Γ F (.adt T (αs.map LftVar.ofOpt) τs) y) :
    y = .adt T (αs.map LftVar.ofOpt) τs ∨
      ∃ T_d υs, D.HasTypeDecl T T_d ∧ T_d.constructors.length = 1 ∧
        T_d.ctorExists 0 = [] ∧ αs.length = T_d.lifetimes.length ∧ y = .cons T 0 τs υs ∧
        ∃ hlen : (T_d.fieldTypes 0 αs τs).length = υs.length,
          ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
            SnapErasure D Γ F (T_d.fieldTypes 0 αs τs)[k] υs[k] := by
  generalize hx : Ty.adt T (αs.map LftVar.ofOpt) τs = x at h
  cases h with
  | refl => subst hx; exact Or.inl rfl
  | unfold hd hone hex hlenα hlen h =>
    injection hx
    subst_free
    exact Or.inr ⟨_, _, hd, hone, hex, hlenα, rfl, hlen, h⟩
  | _ => simp only [reduceCtorEq] at hx

/-- Two successive erasures compose into one erasure at the union index. -/
theorem trans {Γ : LftCtx} {F : LftSet} {x y : Ty} (h₁ : SnapErasure D Γ F x y) :
    ∀ {G : LftSet} {z : Ty}, SnapErasure D Γ G y z → SnapErasure D Γ (F ∪ G) x z := by
  induction h₁ with
  | refl => exact fun h₂ => h₂.union_right
  | tuple hlen _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .tuple hlen fun i hi => ih i hi .refl
      | tuple hlen₂ h₂ =>
          exact .tuple (hlen.trans hlen₂) fun i hi => ih i hi (h₂ i (by omega))
  | mutBorrow _ ih =>
      intro G z h₂
      obtain ⟨c'', rfl, h₂'⟩ := inv_mutBorrow h₂
      exact .mutBorrow (filterLe_union (ih h₂'))
  | mutLoan _ ih =>
      intro G z h₂
      obtain ⟨τ'', rfl, h₂'⟩ := inv_mutLoan h₂
      exact .mutLoan (ih h₂')
  | shrLoanKeep _ ih =>
      intro G z h₂
      rcases inv_shrLoan h₂ with ⟨τ'', rfl, h₂'⟩ | ⟨hs, h₂'⟩
      · exact .shrLoanKeep (ih h₂')
      · obtain ⟨γ, hγ, hle⟩ := hs
        exact .shrLoanDrop ⟨γ, Finset.mem_union_right _ hγ, hle⟩ (ih h₂')
  | shrLoanDrop hs _ ih =>
      intro G z h₂
      obtain ⟨γ, hγ, hle⟩ := hs
      exact .shrLoanDrop ⟨γ, Finset.mem_union_left _ hγ, hle⟩ (ih h₂)
  | resBorrow _ ih =>
      intro G z h₂
      obtain ⟨p'', rfl, h₂'⟩ := inv_resBorrow h₂
      exact .resBorrow (filterLe_union (ih h₂'))
  | resLoan _ _ ihc ihf =>
      intro G z h₂
      obtain ⟨c'', f'', rfl, hc₂, hf₂⟩ := inv_resLoan h₂
      exact .resLoan (filterLe_union (ihc hc₂)) (ihf hf₂)
  | box _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .box (ih .refl)
      | box h₂ => exact .box (ih h₂)
  | unfold hd hone hex hlenα hlen _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .unfold hd hone hex hlenα hlen fun k hk => ih k hk .refl
      | cons hlen₂ h₂ =>
          exact .unfold hd hone hex hlenα (hlen.trans hlen₂) fun k hk => ih k hk (h₂ k (by omega))
  | cons hlen _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .cons hlen fun k hk => ih k hk .refl
      | cons hlen₂ h₂ => exact .cons (hlen.trans hlen₂) fun k hk => ih k hk (h₂ k (by omega))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro G z h₂
      cases h₂ with
      | refl => exact .ifThenElse (ih₀ .refl) (ih₁ .refl)
      | ifThenElse h₀ h₁ => exact .ifThenElse (ih₀ h₀) (ih₁ h₁)
  | variants hV hnone hlen _ ih =>
      intro G z h₂
      cases h₂ with
      | refl =>
          exact .variants hV hnone hlen
            (fun n υs υs' h h' k hk hk' => ih n υs υs' h h' k hk hk' .refl)
      | variants hV₂ hnone₂ hlen₂ h₂ =>
          refine .variants (hV.trans hV₂) (fun n => (hnone n).trans (hnone₂ n))
            (fun n υs υs'' h h'' => ?_) (fun n υs υs'' h h'' k hk hk'' => ?_)
          · obtain ⟨υs', h'⟩ := Option.ne_none_iff_exists'.mp
              (fun e => by simp [(hnone n).mpr e] at h)
            exact (hlen n υs υs' h h').trans (hlen₂ n υs' υs'' h' h'')
          · obtain ⟨υs', h'⟩ := Option.ne_none_iff_exists'.mp
              (fun e => by simp [(hnone n).mpr e] at h)
            have hl := hlen n υs υs' h h'
            exact ih n υs υs' h h' k hk (by omega) (h₂ n υs' υs'' h' h'' k (by omega) hk'')

/-- **Joining two erasures.** Two erasures of a value at the same index can be
    erased further to a common value: drop the loans either of them drops, and
    unfold the structures either of them unfolds. -/
theorem join {Γ : LftCtx} {F : LftSet} {x x₁ : Ty} (h₁ : SnapErasure D Γ F x x₁) :
    ∀ {x₂ : Ty}, SnapErasure D Γ F x x₂ →
      ∃ x₃, SnapErasure D Γ F x₁ x₃ ∧ SnapErasure D Γ F x₂ x₃ := by
  induction h₁ with
  | refl => exact fun {x₂} h₂ => ⟨x₂, h₂, .refl⟩
  | @tuple F xs xs' hlen _ ih =>
      intro x₂ h₂
      obtain ⟨ys, rfl, hlen₂, hi₂⟩ := inv_tuple h₂
      obtain ⟨zs, hzs, hP⟩ := exists_list (n := xs.length)
        (P := fun i z => ∀ hi : i < xs.length,
          SnapErasure D Γ F (xs'[i]'(by omega)) z ∧ SnapErasure D Γ F (ys[i]'(by omega)) z)
        (fun i hi => by
          obtain ⟨z, hz₁, hz₂⟩ := ih i hi (hi₂ i hi)
          exact ⟨z, fun _ => ⟨hz₁, hz₂⟩⟩)
      exact ⟨.tuple zs, .tuple (by omega) fun i hi => (hP i (by omega) (by omega)).1,
        .tuple (by omega) fun i hi => (hP i (by omega) (by omega)).2⟩
  | mutBorrow _ ih =>
      intro x₂ h₂
      obtain ⟨c₂, rfl, hi₂⟩ := inv_mutBorrow h₂
      obtain ⟨c₃, h₁₃, h₂₃⟩ := ih hi₂
      exact ⟨_, .mutBorrow h₁₃, .mutBorrow h₂₃⟩
  | mutLoan _ ih =>
      intro x₂ h₂
      obtain ⟨τ₂, rfl, hi₂⟩ := inv_mutLoan h₂
      obtain ⟨τ₃, h₁₃, h₂₃⟩ := ih hi₂
      exact ⟨_, .mutLoan h₁₃, .mutLoan h₂₃⟩
  | shrLoanKeep _ ih =>
      intro x₂ h₂
      rcases inv_shrLoan h₂ with ⟨τ₂, rfl, hi₂⟩ | ⟨hs, hi₂⟩
      · obtain ⟨τ₃, h₁₃, h₂₃⟩ := ih hi₂
        exact ⟨_, .shrLoanKeep h₁₃, .shrLoanKeep h₂₃⟩
      · obtain ⟨τ₃, h₁₃, h₂₃⟩ := ih hi₂
        exact ⟨τ₃, .shrLoanDrop hs h₁₃, h₂₃⟩
  | shrLoanDrop hs _ ih =>
      intro x₂ h₂
      rcases inv_shrLoan h₂ with ⟨τ₂, rfl, hi₂⟩ | ⟨-, hi₂⟩
      · obtain ⟨τ₃, h₁₃, h₂₃⟩ := ih hi₂
        exact ⟨τ₃, h₁₃, .shrLoanDrop hs h₂₃⟩
      · exact ih hi₂
  | resBorrow _ ih =>
      intro x₂ h₂
      obtain ⟨p₂, rfl, hi₂⟩ := inv_resBorrow h₂
      obtain ⟨p₃, h₁₃, h₂₃⟩ := ih hi₂
      exact ⟨_, .resBorrow h₁₃, .resBorrow h₂₃⟩
  | resLoan _ _ ihc ihf =>
      intro x₂ h₂
      obtain ⟨c₂, f₂, rfl, hc₂, hf₂⟩ := inv_resLoan h₂
      obtain ⟨c₃, hc₁₃, hc₂₃⟩ := ihc hc₂
      obtain ⟨f₃, hf₁₃, hf₂₃⟩ := ihf hf₂
      exact ⟨_, .resLoan hc₁₃ hf₁₃, .resLoan hc₂₃ hf₂₃⟩
  | box _ ih =>
      intro x₂ h₂
      obtain ⟨τ₂, rfl, hi₂⟩ := inv_box h₂
      obtain ⟨τ₃, h₁₃, h₂₃⟩ := ih hi₂
      exact ⟨_, .box h₁₃, .box h₂₃⟩
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen h ih =>
      intro x₂ h₂
      rcases inv_adt h₂ with rfl | ⟨T_d₂, υs₂, hd₂, -, -, -, rfl, hlen₂, hi₂⟩
      · exact ⟨_, .refl, .unfold hd hone hex hlenα hlen h⟩
      · obtain rfl := hd.unique hd₂
        obtain ⟨zs, hzs, hP⟩ := exists_list (n := (T_d.fieldTypes 0 αs τs).length)
          (P := fun k z => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
            SnapErasure D Γ F (υs[k]'(by omega)) z ∧ SnapErasure D Γ F (υs₂[k]'(by omega)) z)
          (fun k hk => by
            obtain ⟨z, hz₁, hz₂⟩ := ih k hk (hi₂ k hk)
            exact ⟨z, fun _ => ⟨hz₁, hz₂⟩⟩)
        exact ⟨.cons T 0 τs zs, .cons (by omega) fun k hk => (hP k (by omega) (by omega)).1,
          .cons (by omega) fun k hk => (hP k (by omega) (by omega)).2⟩
  | @cons F T n τs υs υs' hlen _ ih =>
      intro x₂ h₂
      obtain ⟨υs₂, rfl, hlen₂, hi₂⟩ := inv_cons h₂
      obtain ⟨zs, hzs, hP⟩ := exists_list (n := υs.length)
        (P := fun k z => ∀ hk : k < υs.length,
          SnapErasure D Γ F (υs'[k]'(by omega)) z ∧ SnapErasure D Γ F (υs₂[k]'(by omega)) z)
        (fun k hk => by
          obtain ⟨z, hz₁, hz₂⟩ := ih k hk (hi₂ k hk)
          exact ⟨z, fun _ => ⟨hz₁, hz₂⟩⟩)
      exact ⟨.cons T n τs zs, .cons (by omega) fun k hk => (hP k (by omega) (by omega)).1,
        .cons (by omega) fun k hk => (hP k (by omega) (by omega)).2⟩
  | ifThenElse _ _ ih₀ ih₁ =>
      intro x₂ h₂
      obtain ⟨τ₀₂, τ₁₂, rfl, h₀₂, h₁₂⟩ := inv_ifThenElse h₂
      obtain ⟨τ₀₃, h₀₁₃, h₀₂₃⟩ := ih₀ h₀₂
      obtain ⟨τ₁₃, h₁₁₃, h₁₂₃⟩ := ih₁ h₁₂
      exact ⟨_, .ifThenElse h₀₁₃ h₁₁₃, .ifThenElse h₀₂₃ h₁₂₃⟩
  | @variants F T τs V V₁ hV hnone hlen _ ih =>
      intro x₂ h₂
      obtain ⟨V₂, rfl, hV₂, hnone₂, hlen₂, hi₂⟩ := inv_variants h₂
      have hget₁ : ∀ n υs₁, Variants.lookup V₁ n = some υs₁ →
          ∃ υs υs₂, Variants.lookup V n = some υs ∧ Variants.lookup V₂ n = some υs₂ := by
        intro n υs₁ h₁
        obtain ⟨υs, h⟩ := Option.ne_none_iff_exists'.mp
          (show Variants.lookup V n ≠ none from fun e => by simp [(hnone n).mp e] at h₁)
        obtain ⟨υs₂, h₂⟩ := Option.ne_none_iff_exists'.mp
          (show Variants.lookup V₂ n ≠ none from fun e => by simp [(hnone₂ n).mpr e] at h)
        exact ⟨υs, υs₂, h, h₂⟩
      have hget₂ : ∀ n υs₂, Variants.lookup V₂ n = some υs₂ →
          ∃ υs υs₁, Variants.lookup V n = some υs ∧ Variants.lookup V₁ n = some υs₁ := by
        intro n υs₂ h₂
        obtain ⟨υs, h⟩ := Option.ne_none_iff_exists'.mp
          (show Variants.lookup V n ≠ none from fun e => by simp [(hnone₂ n).mp e] at h₂)
        obtain ⟨υs₁, h₁⟩ := Option.ne_none_iff_exists'.mp
          (show Variants.lookup V₁ n ≠ none from fun e => by simp [(hnone n).mpr e] at h)
        exact ⟨υs, υs₁, h, h₁⟩
      obtain ⟨W, hW, hnoneW, hPW⟩ := exists_variants (V := V)
        (P := fun n k z => ∀ υs₁ υs₂, Variants.lookup V₁ n = some υs₁ →
          Variants.lookup V₂ n = some υs₂ → ∀ (hk₁ : k < υs₁.length) (hk₂ : k < υs₂.length),
            SnapErasure D Γ F υs₁[k] z ∧ SnapErasure D Γ F υs₂[k] z)
        (fun n υs h k hk => by
          by_cases hc : ∃ υs₁ υs₂, Variants.lookup V₁ n = some υs₁ ∧
              Variants.lookup V₂ n = some υs₂ ∧ k < υs₁.length ∧ k < υs₂.length
          · obtain ⟨υs₁, υs₂, h₁, h₂', hk₁, hk₂⟩ := hc
            obtain ⟨z, hz₁, hz₂⟩ := ih n υs υs₁ h h₁ k hk hk₁ (hi₂ n υs υs₂ h h₂' k hk hk₂)
            refine ⟨z, fun υs₁' υs₂' h₁' h₂'' _ _ => ?_⟩
            obtain rfl := Option.some.inj (h₁.symm.trans h₁')
            obtain rfl := Option.some.inj (h₂'.symm.trans h₂'')
            exact ⟨hz₁, hz₂⟩
          · exact ⟨.lit .bool, fun υs₁ υs₂ h₁ h₂' hk₁ hk₂ =>
              absurd ⟨υs₁, υs₂, h₁, h₂', hk₁, hk₂⟩ hc⟩)
      refine ⟨.variants T τs W,
        .variants (hV.symm.trans hW.symm) (fun n => (hnone n).symm.trans (hnoneW n))
          (fun n υs₁ ws h₁ hw => ?_) (fun n υs₁ ws h₁ hw k hk₁ hkw => ?_),
        .variants (hV₂.symm.trans hW.symm) (fun n => (hnone₂ n).symm.trans (hnoneW n))
          (fun n υs₂ ws h₂ hw => ?_) (fun n υs₂ ws h₂ hw k hk₂ hkw => ?_)⟩
      · obtain ⟨υs, υs₂, h, -⟩ := hget₁ n υs₁ h₁
        rw [(hPW n υs ws h hw).1]
        exact (hlen n υs υs₁ h h₁).symm
      · obtain ⟨υs, υs₂, h, h₂⟩ := hget₁ n υs₁ h₁
        have := (hPW n υs ws h hw).1
        have := hlen n υs υs₁ h h₁
        have := hlen₂ n υs υs₂ h h₂
        exact ((hPW n υs ws h hw).2 k hkw υs₁ υs₂ h₁ h₂ hk₁ (by omega)).1
      · obtain ⟨υs, υs₁, h, -⟩ := hget₂ n υs₂ h₂
        rw [(hPW n υs ws h hw).1]
        exact (hlen₂ n υs υs₂ h h₂).symm
      · obtain ⟨υs, υs₁, h, h₁⟩ := hget₂ n υs₂ h₂
        have := (hPW n υs ws h hw).1
        have := hlen n υs υs₁ h h₁
        have := hlen₂ n υs υs₂ h h₂
        exact ((hPW n υs ws h hw).2 k hkw υs₁ υs₂ h₁ h₂ (by omega) hk₂).2

/-! ### Transfer across a change of lifetime context -/

/-- **Re-erasure.** An erasure in `Γ₁` is matched by an erasure in `Γ₂` that keeps
    every shared loan whose lifetime is dead in `Γ'`; at `Γ'` the latter is below
    the former, for a well-formed erased value. -/
theorem transfer (hD : D.WellFormed) {Γ₁ Γ₂ Γ' : LftCtx}
    (hle : ∀ {a b : Option Lifetime}, LftLe Γ₁ a b → ¬ LftDead Γ' a → LftLe Γ₂ a b)
    (hdead : ∀ {a b : Option Lifetime}, LftLe Γ₁ a b → LftDead Γ' b → LftDead Γ' a)
    (hlive : ∀ {a : Option Lifetime}, LftLiveOpt Γ₁ a → ¬ LftDead Γ' a →
      LftLiveOpt Γ₂ a)
    {F₁ : LftSet} {x y : Ty} (h : SnapErasure D Γ₁ F₁ x y) (hw : x.WellFormed D Δ) :
    ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ₂ F₂ a ∨ LftDead Γ' a) →
      ∃ y', SnapErasure D Γ₂ F₂ x y' ∧ ∀ G, Subtype D Δ Γ' G y' y := by
  have hfl : ∀ {μ : Option Lifetime} {F₁ F₂ : LftSet},
      (∀ a ∈ F₁, LftSubsumed Γ₂ F₂ a ∨ LftDead Γ' a) →
      ∀ a ∈ LftSet.filterLe Γ₁ μ F₁,
        LftSubsumed Γ₂ (LftSet.filterLe Γ₂ μ F₂) a ∨ LftDead Γ' a := by
    intro μ F₁ F₂ hF a ha
    obtain ⟨hla, hμ, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
    by_cases hda : LftDead Γ' a
    · exact Or.inr hda
    · rcases hF b hb with ⟨c, hc, hbc⟩ | hdb
      · exact Or.inl ⟨a, LftSet.mem_filterLe.mpr ⟨hlive hla hda, hle hμ hda, c, hc,
          .trans (hle hab hda) hbc⟩, .refl⟩
      · exact (hda (hdead hab hdb)).elim
  revert hw
  induction h with
  | refl => exact fun _ _ _ => ⟨_, .refl, fun _ => .refl⟩
  | @tuple F xs xs' hlen _ ih =>
      intro hw F₂ hF
      have hws := Ty.WellFormed.tuple_iff.mp hw
      obtain ⟨ys, hys, hP⟩ := exists_list (n := xs.length)
        (P := fun i y => ∀ hi : i < xs.length, SnapErasure D Γ₂ F₂ xs[i] y ∧
          ∀ G, Subtype D Δ Γ' G y (xs'[i]'(by omega)))
        (fun i hi => by
          obtain ⟨y, hy, hs⟩ := ih i hi (hws _ (List.getElem_mem hi)) hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.tuple ys, .tuple hys.symm (fun i hi => (hP i (by omega) hi).1),
        fun G => .tuple rfl rfl (by omega) (fun i hi => (hP i hi (by omega)).2 G)⟩
  | mutBorrow _ ih =>
      intro hw F₂ hF
      have hr := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨c, hc, hs⟩ := ih hr.2.2.1 (hfl hF)
      exact ⟨_, .mutBorrow hc, fun G => .mutBorrow rfl rfl (.refl) (.refl) (hs _)⟩
  | mutLoan _ ih =>
      intro hw F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hF
      exact ⟨_, .mutLoan hτ, fun G => .mutLoan rfl rfl (.refl) (hs G)⟩
  | shrLoanKeep _ ih =>
      intro hw F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hF
      exact ⟨_, .shrLoanKeep hτ, fun G => .shrLoan rfl rfl (.refl) (hs _)⟩
  | @shrLoanDrop F δ τ τ' hδ _ ih =>
      intro hw F₂ hF
      obtain ⟨τ₂, hτ, hs⟩ := ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hF
      by_cases hd : LftDead Γ' δ
      · exact ⟨_, .shrLoanKeep hτ, fun G => .shrLoanDeadLeftOld rfl rfl (by decide) hd (hs G)⟩
      · obtain ⟨γ, hγ, hδγ⟩ := hδ
        rcases hF γ hγ with ⟨c, hc, hγc⟩ | hdγ
        · exact ⟨τ₂, .shrLoanDrop ⟨c, hc, .trans (hle hδγ hd) hγc⟩ hτ, hs⟩
        · exact (hd (hdead hδγ hdγ)).elim
  | resBorrow _ ih =>
      intro hw F₂ hF
      have hr := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨p, hp, hs⟩ := ih hr.2.1 (hfl hF)
      exact ⟨_, .resBorrow hp,
        fun G => .resBorrow rfl rfl (.refl) (.refl) (hs _) (.refl)⟩
  | resLoan _ _ ihc ihf =>
      intro hw F₂ hF
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨c, hc, hsc⟩ := ihc hwc (hfl hF)
      obtain ⟨f, hf, hsf⟩ := ihf hwf hF
      exact ⟨_, .resLoan hc hf,
        fun G => .resLoan rfl rfl (.refl) (.refl) (.refl) (hsc _) (hsf G)⟩
  | box _ ih =>
      intro hw F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih (Ty.WellFormed.box_iff.mp hw) hF
      exact ⟨_, .box hτ, fun G => .box rfl rfl (hs G)⟩
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro hw F₂ hF
      have hargs := (Ty.WellFormed.adt_iff.mp hw).2.1
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hw
      obtain ⟨ys, hys, hP⟩ := exists_list (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D Γ₂ F₂ (T_d.fieldTypes 0 αs τs)[k] y ∧
          ∀ G, Subtype D Δ Γ' G y (υs[k]'(by omega)))
        (fun k hk => by
          obtain ⟨y, hy, hs⟩ := ih k hk (hfw k hk) hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.cons T 0 τs ys,
        .unfold hd hone hex hlenα hys.symm (fun k hk => (hP k (by omega) hk).1),
        fun G => .cons rfl rfl rfl (fun _ _ => .refl) (by omega)
          (fun k hk => (hP k hk (by omega)).2 G)⟩
  | @cons F T n τs υs υs' hlen _ ih =>
      intro hw F₂ hF
      have hr := Ty.WellFormed.cons_iff.mp hw
      obtain ⟨ys, hys, hP⟩ := exists_list (n := υs.length)
        (P := fun k y => ∀ hk : k < υs.length, SnapErasure D Γ₂ F₂ υs[k] y ∧
          ∀ G, Subtype D Δ Γ' G y (υs'[k]'(by omega)))
        (fun k hk => by
          obtain ⟨y, hy, hs⟩ := ih k hk (hr.2.2 _ (List.getElem_mem hk)) hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hP k (by omega) hk).1),
        fun G => .cons rfl rfl rfl (fun _ _ => .refl) (by omega)
          (fun k hk => (hP k hk (by omega)).2 G)⟩
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw F₂ hF
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨τ₀, h₀, hs₀⟩ := ih₀ hw₀ hF
      obtain ⟨τ₁, h₁, hs₁⟩ := ih₁ hw₁ hF
      exact ⟨_, .ifThenElse h₀ h₁, fun G => .ifThenElse rfl rfl (hs₀ G) (hs₁ G)⟩
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro hw F₂ hF
      obtain ⟨-, ⟨T_d, hd, hτ, hctors, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
      have hget : ∀ n υs, Variants.lookup V n = some υs → ∃ υs', Variants.lookup V' n = some υs' :=
        fun n υs h => Option.ne_none_iff_exists'.mp (fun e => by simp [(hnone n).mpr e] at h)
      obtain ⟨W, hW, hnoneW, hPW⟩ := exists_variants (V := V)
        (P := fun n k y => ∀ υs υs', Variants.lookup V n = some υs →
          Variants.lookup V' n = some υs' → ∀ (hk : k < υs.length) (hk' : k < υs'.length),
            SnapErasure D Γ₂ F₂ υs[k] y ∧ ∀ G, Subtype D Δ Γ' G y υs'[k])
        (fun n υs h k hk => by
          obtain ⟨υs', h'⟩ := hget n υs h
          have := hlen n υs υs' h h'
          obtain ⟨y, hy, hs⟩ := ih n υs υs' h h' k hk (by omega)
            (hw.variants_inv.2 n υs h k hk) hF
          refine ⟨y, fun υs₀ υs₀' h₀ h₀' _ _ => ?_⟩
          obtain rfl := Option.some.inj (h.symm.trans h₀)
          obtain rfl := Option.some.inj (h'.symm.trans h₀')
          exact ⟨hy, hs⟩)
      have hgetW : ∀ n ws, Variants.lookup W n = some ws → ∃ υs, Variants.lookup V n = some υs :=
        fun n ws h => Option.ne_none_iff_exists'.mp (fun e => by simp [(hnoneW n).mp e] at h)
      refine ⟨.variants T τs W, .variants hW.symm hnoneW
          (fun n υs ws h hw' => (hPW n υs ws h hw').1.symm)
        (fun n υs ws h hw' k hk hkw => ?_), fun G => ?_⟩
      · obtain ⟨υs', h'⟩ := hget n υs h
        have := hlen n υs υs' h h'
        have := (hPW n υs ws h hw').1
        exact ((hPW n υs ws h hw').2 k hkw υs υs' h h' hk (by omega)).1
      · refine .variants rfl rfl hd rfl hτ.symm (fun _ _ => .refl) (hW.trans hV)
          (hV.symm.trans hctors.symm)
          (fun n hn e => hn ((hnoneW n).mp ((hnone n).mpr e)))
          (fun n ws υs' h => ?_) (fun n ws υs' h k hk hk' => ?_) rfl
          (fun n υs' h => absurd ((hnone n).mp ((hnoneW n).mpr h.1)) (by simp [h.2]))
          (fun n υs' h => absurd ((hnone n).mp ((hnoneW n).mpr h.1)) (by simp [h.2]))
        · obtain ⟨υs, h₀⟩ := hgetW n ws h.1
          exact (hPW n υs ws h₀ h.1).1.trans (hlen n υs υs' h₀ h.2)
        · obtain ⟨υs, h₀⟩ := hgetW n ws h.1
          have := (hPW n υs ws h₀ h.1).1
          exact ((hPW n υs ws h₀ h.1).2 k hk υs υs' h₀ h.2 (by omega) hk').2 G

/-- Re-erasure into a killed context. -/
theorem transfer_kill (hD : D.WellFormed) {Γ : LftCtx} (α : Option Lifetime) {F : LftSet}
    {x y : Ty} (h : SnapErasure D Γ F x y) (hw : x.WellFormed D Δ) :
    ∃ y', SnapErasure D (Γ.killOpt α) F x y' ∧ ∀ G, Subtype D Δ (Γ.killOpt α) G y' y :=
  h.transfer hD (fun hab _ => hab.kill_mono α) (fun hab hdb => hdb.leDead (hab.kill_mono α))
    (fun hla hd => LftLiveOpt.of_not_dead_of_live hla hd) hw
    (fun a ha => Or.inl (subsumed_self a ha))

/-- Re-erasure out of a killed context. -/
theorem transfer_unkill (hD : D.WellFormed) {Γ : LftCtx} (α : Option Lifetime) {F : LftSet}
    {x y : Ty} (h : SnapErasure D (Γ.killOpt α) F x y) (hw : x.WellFormed D Δ) :
    ∃ y', SnapErasure D Γ F x y' ∧ ∀ G, Subtype D Δ (Γ.killOpt α) G y' y :=
  h.transfer hD (fun hab hd => hab.kill_not_dead_inv hd)
    (fun hab hdb => hdb.leDead hab) (fun hla _ => hla.of_kill) hw
    (fun a ha => Or.inl (subsumed_self a ha))

end SnapErasure

/-! ### Erasure inside a declared field type

The `Subtype-Adt` case of the pullback compares two instantiations of the same
declared field types. An erasure of the target instantiation follows the shape
of the declared type (erasure never enters a contravariant position), except at
a type variable, where it is an erasure of the corresponding target argument,
and at a nested single-constructor ADT, where it unfolds into the nested
declaration. The induction is therefore on the erasure, not on the type. -/

/-- The instantiated field types of a nested declaration commute with an outer
    instantiation, read positionally. -/
theorem TypeDecl.fieldTypes_substDecl_getElem {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Ty}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl U U_d) (hυ : U_d.typeVars.length ≤ υs.length)
    {k : Nat} (hk : k < (U_d.fieldTypes n βs υs).length) :
    ((U_d.fieldTypes n βs υs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs =
      (U_d.fieldTypes n (βs.map (fun b => b.bind (T_d.lftArg αs)))
        (υs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k]'(by
          simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk) := by
  simp only [← TypeDecl.fieldTypes_substDecl (T_d := T_d) (αs := αs) (τs := τs) hD hd hυ,
    List.getElem_map]

/-- The type-variable case of `SnapErasure.pullback_substDecl`. -/
theorem SnapErasure.pullback_var {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Ty), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Ty} (E : SnapErasure D Γ F₁ t t')
    {i : Nat} (hi : i < T_d.typeVars.length) (hle : .covariant ≤ (T_d.typeVars[i]).variance)
    (hf : (Ty.var (T_d.typeVars[i]).name).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂
        ((Ty.var (T_d.typeVars[i]).name).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
      Subtype D Δ Γ G e t' := by
  subst hf
  simp only [tyD] at hargs
  simp only [Ty.substDecl] at E ⊢
  obtain ⟨a', ha, hs⟩ := hargs i hi hle F₁ G t' E
  exact ⟨a', ha.mono hF, hs⟩

/-- No declared type is a conditional. -/
private theorem WfVariance.not_ifThenElse {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {s : SymbolicId} {a b : Ty} :
    ¬ WfVariance D p T_d (.ifThenElse s a b) := by
  intro h
  cases h with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- An instantiated declared binder, read in the lifted form of a borrow. -/
private theorem substLftVar_name (T_d : TypeDecl) (αs : List (Option Lifetime)) (a : Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      (T_d.lftArg αs a >>= fun β => pure (LftVar.free β)) := by
  exact TypeDecl.substLftVar_bind T_d αs (some a)

private theorem substLftVar_name_eq {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {a : Lifetime} {αt : Option Lifetime}
    (h : T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      (αt >>= fun β => pure (LftVar.free β))) :
    αt = T_d.lftArg αs a := by
  rw [substLftVar_name, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt] at h
  exact (LftVar.ofOpt_inj.mp h).symm

/-- The type-variable case of `SnapErasure.pullback_substDecl`, read off the
    well-formedness bundle of the declared type. -/
private theorem SnapErasure.pullback_var_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Ty), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Ty} (E : SnapErasure D Γ F₁ t t') {a : String}
    (hv : WfDeclTy D .covariant T_d (.var a))
    (hf : (Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ x ∈ F₁, LftSubsumed Γ F₂ x) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂ ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
      Subtype D Δ Γ G e t' := by
  cases hv.variance with
  | var hi heq hname hle =>
      cases heq
      subst hname
      exact SnapErasure.pullback_var hargs E hi hle hf hF G
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- **Erasure pullback inside a declared type (SP).** Given the header comparison
    of two instantiations `(αs, τs)` and `(αs', τs')` of `T_d` and a pullback for
    the covariantly used type arguments, an erasure of the target instantiation
    of a declared type `f` lifts to an erasure of its source instantiation.
    `SnapErasure` has no function-pointer rule: a function pointer is only
    reached by `refl`. -/
theorem SnapErasure.pullback_substDecl {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hok : SubstWfOkC D T_d Δ τs τs')
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hsub : ∀ {p : Variance} {f : Ty}, WfDeclTy D p T_d f →
      SubtypeV D Δ Γ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (f.substDecl T_d (αs'.map LftVar.ofOpt) τs'))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Ty), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Ty} (E : SnapErasure D Γ F₁ t t') :
    ∀ {f : Ty}, f.substDecl T_d (αs'.map LftVar.ofOpt) τs' = t →
      WfDeclTy D .covariant T_d f →
      ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ F₂ a) → ∀ (G : LftSet),
      ∃ e, SnapErasure D Γ F₂ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
        Subtype D Δ Γ G e t' := by
  induction E with
  | refl =>
      intro f hf hv F₂ _ G
      subst hf
      exact ⟨_, .refl, (hsub hv).out_cov.of_empty_alpha⟩
  | @tuple F₁ xs xs' hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.tuple hlen h) hv hf hF G
      | tuple fs =>
          simp only [Ty.substDecl, Ty.tuple.injEq] at hf
          subst hf
          have hfs := hv.tuple_inv
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
              Subtype D Δ Γ G e (xs'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                (hfs k hk) hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Ty.substDecl]
          refine ⟨.tuple es, .tuple (by simpa using hes.symm) (fun k hk => ?_),
            .tuple rfl rfl (by simp at hlen; omega) (fun k hk => ?_)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · exact (hP k (by omega) (by omega)).2
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
          | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @mutBorrow F₁ αt pt ct ct' hc ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.mutBorrow hc) hv hf hF G
      | mutBorrow α fp fc =>
          obtain ⟨i, hi, hα, hle, hgc⟩ := hv.mutBorrow_inv
          have hgp := hv.mutBorrow_inv_promise
          subst hα
          simp only [Ty.substDecl, Ty.mutBorrow.injEq] at hf
          obtain ⟨hαt, rfl, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          have hle' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          obtain ⟨e, he, hs⟩ := ih rfl hgc (SnapErasure.filterLe_subsumed hle' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutBorrow he,
            .mutBorrow rfl rfl hle' (hsub hgp).out_contra hs⟩
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
          | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @mutLoan F₁ αt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.mutLoan h) hv hf hF G
      | mutLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.mutLoan_inv
          subst hα
          simp only [Ty.substDecl, Ty.mutLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutLoan he, .mutLoan rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _
          | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @shrLoanKeep F₁ δt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.shrLoanKeep h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Ty.substDecl, Ty.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF (insert (T_d.lftArg αs' (T_d.lifetimes[i]).name) G)
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .shrLoanKeep he, .shrLoanOld rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _
          | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @shrLoanDrop F₁ δt τt τt' hδ h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.shrLoanDrop hδ h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Ty.substDecl, Ty.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          obtain ⟨γ, hγ, hδγ⟩ := hδ
          obtain ⟨γ', hγ', hγγ'⟩ := hF γ hγ
          have hle' : LftLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name)
              (T_d.lftArg αs' (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨e, .shrLoanDrop ⟨γ', hγ', (hle'.trans hδγ).trans hγγ'⟩ he, hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _
          | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @resBorrow F₁ αt βt pt pt' ft hp ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.resBorrow hp) hv hf hF G
      | resBorrow α fp β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hff⟩ := hv.resBorrow_invTF
          subst hα hβ
          simp only [Ty.substDecl, Ty.resBorrow.injEq] at hf
          obtain ⟨hαt, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hβ' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[j]).name)
              (T_d.lftArg αs (T_d.lifetimes[j]).name) := LftComp.of_le hβle (hlft j hj)
          obtain ⟨e, he, hs⟩ := ih rfl hfp (SnapErasure.filterLe_subsumed hβ' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[j]).name) G)
          simp only [Ty.substDecl, substLftVar_name]
          exact ⟨_, .resBorrow he, .resBorrow rfl rfl (LftComp.of_le hαle (hlft i hi)) hβ' hs
            (hsub hff).out_contra⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
          | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @resLoan F₁ αt βt pt ct ct' ft ft' hc hf' ihc ihf =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.resLoan hc hf') hv hf hF G
      | resLoan α fp fc β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hfc, hff⟩ := hv.resLoan_invTF
          subst hα hβ
          simp only [Ty.substDecl, Ty.resLoan.injEq] at hf
          obtain ⟨hαt, rfl, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hα' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hαle (hlft i hi)
          obtain ⟨ec, hec, hsc⟩ := ihc rfl hfc (SnapErasure.filterLe_subsumed hα' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          obtain ⟨ef, hef, hsf⟩ := ihf rfl hff hF G
          simp only [Ty.substDecl, substLftVar_name]
          exact ⟨_, .resLoan hec hef, .resLoan rfl rfl hα' (LftComp.of_le hβle (hlft j hj))
            (hsub hfp).out_contra hsc hsf⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
          | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @box F₁ τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.box h) hv hf hF G
      | box f₀ =>
          simp only [Ty.substDecl, Ty.box.injEq] at hf
          subst hf
          obtain ⟨e, he, hs⟩ := ih rfl hv.box_inv hF G
          simp only [Ty.substDecl]
          exact ⟨_, .box he, .box rfl rfl hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
          | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @unfold F₁ U U_d βt υt ws hd hone hex hlenα hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.unfold hd hone hex hlenα hlen h) hv hf hF G
      | adt U₀ cs₀ υs₀ =>
          have hvv := hv.variance
          cases hvv with
          | @adt _ _ _ U₁ U_d₀ βs₀ υs₁ heq hd₀ hlenα₀ hlenτ₀ _ _ =>
              injection heq with hU hcs hυs
              subst hU hcs hυs
              simp only [Ty.substDecl, Ty.adt.injEq, TypeDecl.map_substLftVar_ofOpt] at hf
              obtain ⟨rfl, hβ, rfl⟩ := hf
              have hβ' := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hβ
              subst hβ'
              obtain rfl := hd.unique hd₀
              have hυ : U_d.typeVars.length ≤ υs₀.length := by omega
              have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Ty),
                  (U_d.fieldTypes 0 βs υs).length = (U_d.ctor 0).types.length := by
                simp [TypeDecl.fieldTypes_eq_substDecl]
              obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list
                (n := (U_d.fieldTypes 0 βs₀ υs₀).length)
                (P := fun k e => ∀ hk : k < (U_d.fieldTypes 0 βs₀ υs₀).length,
                  SnapErasure D Γ F₂
                    ((U_d.fieldTypes 0 βs₀ υs₀)[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
                  Subtype D Δ Γ G e (ws[k]'(by rw [← hlen, hlf]; rw [hlf] at hk; exact hk)))
                (fun k hk => by
                  obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType hD hd hv hex hk
                  obtain ⟨e, he, hs⟩ := ih k (by rw [hlf]; rw [hlf] at hk; exact hk)
                    ((hfe _ _).trans (TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk))
                    hf' hF G
                  rw [hfe] at he
                  exact ⟨e, fun _ => ⟨he, hs⟩⟩)
              have hwα := Ty.WellFormed.adt_iff.mp hv.wf
              simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
              refine ⟨.cons U₀ 0 (υs₀.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
                .unfold hd hone hex (by simp only [List.length_map]; exact hlenα₀.symm)
                  (by simp only [hes, hlf]) (fun k hk => ?_),
                .cons rfl rfl (by simp) (fun j hj => ?_)
                  (by simp only [hes, hlf, ← hlen])
                  (fun k hk => (hP k (by omega) (by omega)).2)⟩
              · have hk' : k < (U_d.fieldTypes 0 βs₀ υs₀).length := by
                  rw [hlf]; rw [hlf] at hk; exact hk
                rw [← TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk']
                exact (hP k (by omega) hk').1
              · simp only [List.length_map] at hj
                simp only [List.getElem_map]
                exact Ty.compat_substDecl hok.toSubstWfOk
                  (hwα.2.1 _ (List.getElem_mem hj)).toLayoutBound
          | lit heq => cases heq
          | var _ heq => cases heq
          | tuple heq => cases heq
          | mutBorrow heq => cases heq
          | shrBorrow heq => cases heq
          | mutLoan heq => cases heq
          | resBorrow heq => cases heq
          | resLoan heq => cases heq
          | shrLoan heq => cases heq
          | box heq => cases heq
          | cons heq => cases heq
          | fnPtr heq => cases heq
          | bot heq => cases heq
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
          | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @cons F₁ U n υt ws ws' hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.cons hlen h) hv hf hF G
      | cons U₀ n₀ us fs =>
          simp only [Ty.substDecl, Ty.cons.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
          obtain ⟨hargsW, hfs⟩ := hv.cons_inv
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
              Subtype D Δ Γ G e (ws'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                (hfs k hk) hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Ty.substDecl]
          refine ⟨.cons U₀ n₀ (us.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
            .cons (by simpa using hes.symm) (fun k hk => ?_),
            .cons rfl rfl (by simp) (fun j hj => ?_) (by simp at hlen; omega)
              (fun k hk => (hP k (by omega) (by omega)).2)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Ty.compat_substDecl hok.toSubstWfOk (hargsW _ (List.getElem_mem hj)).toBound
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
          | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _ | fnPtr _ _ _ _
            | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @ifThenElse F₁ s τ₀ τ₁ τ₀' τ₁' h₀ h₁ _ _ =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.ifThenElse h₀ h₁) hv hf hF G
      | ifThenElse _ _ _ => exact absurd hv.variance WfVariance.not_ifThenElse
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
          | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
            | fnPtr _ _ _ _ | symbolic _ _ | variants _ _ _ => simp [Ty.substDecl] at hf
  | @variants F₁ T τs V V' hV hnone hlen h _ =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.variants hV hnone hlen h) hv hf hF G
      | variants _ _ _ => exact hv.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Ty.substDecl] at hf

/-- Erasing a well-formed value keeps it forgettable: the erasure is below the
    value at any index (`SnapErasure.le`), and Forgettable-Subtype moves
    forgettability down. -/
theorem SnapErasure.forgettable {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γe Γ : LftCtx} {F : LftSet} {x x' : Ty} (h : SnapErasure D Γe F x x') :
    ∀ {A : LftSet} {ins : Bool}, x.WellFormedL D Δ → x.Closed →
      Forgettable D Δ Γ A ins x → Forgettable D Δ Γ A ins x' :=
  fun {A} _ hw hl hf => .subtype (h.le hD (hw.toWF hl) Γ A) hf

/-! ### The pullback -/

/-- A forgettable value erases, at `F`, to a value forgettable at the residual
    `G`, at every weaker context and every index containing `A` up to lifetimes
    dead there, whenever the index is covered by `F ∪ G`. Proof-only. -/
private abbrev ErasesForgettable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : LftSet)
    (ins : Bool) (v : Ty) : Prop :=
  ∀ (Γ₂ : LftCtx) (A₂ : LftSet), Ctx.Le Γ Γ₂ → (∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) →
    ∀ (F G : LftSet), LftCovers Γ₂ A₂ F G →
      ∃ x', SnapErasure D Γ₂ F v x' ∧ Forgettable D Δ Γ₂ G ins x'

/-- The erasure pullback at a context and an index: an erasure of the target at
    `F` lifts to an erasure of the source at `F`, the two being related at `G`,
    whenever the index is covered by `F ∪ G`. Proof-only. -/
private abbrev PullAt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : LftSet)
    (x y : Ty) : Prop :=
  ∀ (F G : LftSet) (y' : Ty), LftCovers Γ A F G → SnapErasure D Γ F y y' →
    ∃ x', SnapErasure D Γ F x x' ∧ Subtype D Δ Γ G x' y'

/-- `PullAt` at every weaker context and at every index containing `A` up to
    lifetimes dead there: the monotone form `subtypeBlock_closedRec` needs.
    Proof-only. -/
private abbrev PullUp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : LftSet)
    (x y : Ty) : Prop :=
  ∀ (Γ₂ : LftCtx) (A₂ : LftSet), Ctx.Le Γ Γ₂ → (∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) →
    PullAt D Δ Γ₂ A₂ x y

/-- The variance-indexed form of `PullUp` (at the empty index). Proof-only. -/
private abbrev PullUpV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (x y : Ty) : Prop :=
  p ≠ .contravariant → ∀ (Γ₂ : LftCtx), Ctx.Le Γ Γ₂ → ∀ (F G : LftSet) (b' : Ty),
    SnapErasure D Γ₂ F y b' → ∃ a', SnapErasure D Γ₂ F x a' ∧ Subtype D Δ Γ₂ G a' b'

private theorem pullUp_filterLe {Γ Γ₂ : LftCtx} {μ : Option Lifetime} {A A₂ : LftSet}
    (hΓ : Ctx.Le Γ Γ₂) (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) :
    ∀ a ∈ LftSet.filterLe Γ μ A, a ∈ LftSet.filterLe Γ₂ μ A₂ ∨ LftDead Γ₂ a := by
  intro a ha
  rcases LftSet.filterLe_ctxLe hΓ a ha with ha₂ | hd
  · obtain ⟨hv, hle, γ, hγ, haγ⟩ := LftSet.mem_filterLe.mp ha₂
    rcases hA γ hγ with hγ₂ | hdγ
    · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hle, γ, hγ₂, haγ⟩)
    · exact Or.inr (hdγ.leDead haγ)
  · exact Or.inr hd

private theorem pullUp_insert {Γ₂ : LftCtx} {β : Option Lifetime} {A A₂ : LftSet}
    (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) :
    ∀ a ∈ insert β A, a ∈ insert β A₂ ∨ LftDead Γ₂ a := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Or.inl (Finset.mem_insert_self _ _)
  · exact (hA a ha).imp Finset.mem_insert_of_mem id

private theorem pullUp_kill {Γ₂ : LftCtx} (α : Option Lifetime) {A A₂ : LftSet}
    (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) :
    ∀ a ∈ A, a ∈ A₂ ∨ LftDead (Γ₂.killOpt α) a :=
  fun a ha => (hA a ha).imp id (Ctx.Le.kill_self Γ₂ α).lftDead

private theorem SubtypeMV.monoSE {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {m : SubtypeMode} {p : Variance} {a b : Ty} (h : SubtypeMV D Δ Γ m p a b)
    (hΓ : Ctx.Le Γ Γ') : SubtypeMV D Δ Γ' m p a b := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ)
  | contravariant h => exact .contravariant (h.mono hΓ)
  | invariant h h' => exact .invariant (h.mono hΓ) (h'.mono hΓ)

set_option maxHeartbeats 1000000 in
/-- The erasure pullback on derivations between locally closed values
    (`subtypeBlock_closedRecD`). Every rule is handled as in a plain induction,
    at a weaker context and a larger index; `Subtype-Trans` composes the two
    pullbacks. Forgettability is proved alongside (`ErasesForgettable`): a
    forgettable value has a forgettable erasure, which Forgettable-Subtype obtains
    from the pullback, and which `Subtype-MutLoan-Right` joins with the erasure
    pulled back along its premise (`SnapErasure.join`). The recursive
    well-formedness and the closedness of both endpoints give their full
    well-formedness, which the erasures of the source and the rebuilt rules ask. The
    `fnptr`-mode derivations (premises of Subtype-FnPtr and of `Call` ADT arguments)
    are handled like the regular ones. -/
private theorem Subtype.erasure_pullbackSanitized {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {A : LftSet} {x y : Ty} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormedL D Δ) (hw' : y.WellFormedL D Δ) (hc : x.Closed) (hc' : y.Closed) :
    PullUp D Δ Γ A (x.sanitize []) (y.sanitize []) := by
  refine (subtypeBlock_closedRecD (Δ := Δ) hD
      (fun _ _ _ => True) (fun _ _ _ _ => True)
      (fun Γ A v w => PullUp D Δ Γ A v w)
      (fun Γ p v w => PullUpV D Δ Γ p v w)
      (fun Γ A v w => PullUp D Δ Γ A v w)
      (fun Γ p v w => PullUpV D Δ Γ p v w)
      (fun Γ A ins v => ErasesForgettable D Δ Γ A ins v)
      (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ h₀ h₁ Γ₂ A₂ hΓ hA F G y' hcov hE => by
        obtain ⟨m', hm, hs₂⟩ := h₁ Γ₂ A₂ hΓ hA F G y' hcov hE
        obtain ⟨x', hx, hs₁⟩ := h₀ Γ₂ A₂ hΓ hA F G m' hcov hm
        exact ⟨x', hx, SubtypeM.trans hs₁ hs₂⟩)
      (fun _ _ _ _ _ _ _ h₀ h₁ Γ₂ A₂ hΓ hA F G y' hcov hE => by
        obtain ⟨m', hm, hs₂⟩ := h₁ Γ₂ A₂ hΓ hA F G y' hcov hE
        obtain ⟨x', hx, hs₁⟩ := h₀ Γ₂ A₂ hΓ hA F G m' hcov hm
        exact ⟨x', hx, SubtypeM.trans hs₁ hs₂⟩)
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sVariants ?sConsVariants ?sVariantsCons ?sVariantsAdt
          ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight
            ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants
          ?consVariants ?variantsCons ?variantsAdt ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnVariants ?fnConsVariants
          ?fnVariantsCons ?fnVariantsAdt ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse ?fVariants).2.1 h hw hw' hc hc'
  case sRefl | sLiteralValue | sMutBorrow | sShrBorrow | sMutLoan | sShrLoan
    | sResBorrow | sResBorrowActivate | sResBorrowRight | sSharedResLoan | sSharedResLoanActivate
    | sResLoanDeadRight | sBox | sTuple | sSharedBot | sSharedMutBorrowDeadRight
    | sSharedShrBorrowDeadRight | sMutLoanDeadLeft | sSharedShrLoanLeft
    | sSharedMutLoanRight | sMutLoanRight | sShrLoanRight | sAdt | sCons | sConsAdt | sAdtStruct | sFnPtr
    | sSymbolicElim | sSymbolicSubtype | sIfThenElse | sVariants | sConsVariants | sVariantsCons
    | sVariantsAdt
    | sCovariant | sContravariant | sInvariant =>
      intros; intros; trivial
  case fSubtype =>
    intro _ _ _ _ _ ht _ iht ihf hw hc Γ₂ A₂ hΓ hA F G hcov
    have hc' := (ht.closed_iff hD).mp hc
    have hw' := (ht.wellFormedL_iff hD hc).mp hw
    obtain ⟨y', hy, hfy⟩ := ihf hw' hc' Γ₂ A₂ hΓ hA F G hcov
    obtain ⟨x', hx, hs⟩ := iht hw hw' hc hc' Γ₂ A₂ hΓ hA F G y' hcov hy
    exact ⟨x', hx, .subtype hs hfy⟩
  case fVar =>
    intro _ _ _ _ _ hv hcon _ _ _ _ _ _ _ _ _
    exact ⟨_, .refl, .var hv hcon⟩
  case fBox =>
    intro _ _ _ _ _ hv _ ih hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    obtain ⟨τ', hτ, hf⟩ := ih (Ty.WellFormedL.box_iff.mp hw) (by lcv_close) Γ₂ A₂ hΓ hA F G
      hcov
    exact ⟨_, .box hτ, .box rfl hf⟩
  case fTuple =>
    intro _ _ _ _ τs hv _ ih hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    have hwτ := Ty.WellFormedL.tuple_iff.mp hw
    obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := τs.length)
      (P := fun i y => ∀ hi : i < τs.length, SnapErasure D Γ₂ F τs[i] y ∧
        Forgettable D Δ Γ₂ G _ y)
      (fun i hi => by
        obtain ⟨y, hy, hf⟩ := ih i hi (hwτ _ (List.getElem_mem hi)) (by lcv_close) Γ₂ A₂ hΓ
          hA F G hcov
        exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
    exact ⟨.tuple ys, .tuple hys.symm (fun i hi => (hP i (by omega) hi).1),
      .tuple rfl (fun i hi => (hP i hi (by omega)).2)⟩
  case fLit =>
    intro _ _ _ _ _ hv _ _ _ _ _ _ _ _ _
    exact ⟨_, .refl, .lit hv⟩
  case fMutBorrow =>
    intro _ _ _ _ β _ _ hv hsub _ _ ihf hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    obtain ⟨-, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
    obtain ⟨c', hc', hfc⟩ := ihf hwc (by lcv_close) Γ₂ _ hΓ (pullUp_filterLe hΓ hA)
      (LftSet.filterLe Γ₂ β F) (LftSet.filterLe Γ₂ β G) (hcov.filterLe β)
    have hcp : Subtype D Δ (Γ₂.killOpt β) ∅ c' _ :=
      SubtypeM.trans (hc'.le hD (hwc.toWF (by lcv_close)) _ _) (hsub.mono (hΓ.kill β))
    exact ⟨_, .mutBorrow hc', .mutBorrow rfl hcp hfc⟩
  case fShrBorrow =>
    intro _ _ _ _ _ _ hv _ _ _ _ _ _ _ _ _
    exact ⟨_, .refl, .shrBorrow hv⟩
  case fMutLoan =>
    intro _ _ _ _ _ _ hv _ hallow ih hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    obtain ⟨τ', hτ, hf⟩ := ih (Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) Γ₂ A₂ hΓ hA
      F G hcov
    exact ⟨_, .mutLoan hτ, .mutLoan rfl hf (hallow.imp_right hΓ.lftDead)⟩
  case fShrLoan =>
    intro _ _ _ _ β _ hv _ hallow ih hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
    /- A kept loan stays in the residual index; an erased one is covered by `F`. -/
    have keep : (_ = true ∨ LftDead Γ₂ β ∨ ∃ γ ∈ G, LftLe Γ₂ β γ) →
        ∃ x', SnapErasure D Γ₂ F (.shrLoan (β >>= fun a => pure (LftVar.free a)) _) x' ∧
          Forgettable D Δ Γ₂ G _ x' := fun hallow' => by
      obtain ⟨τ', hτ, hf⟩ := ih hwτ (by lcv_close) Γ₂ _ hΓ (pullUp_insert hA) F _
        (hcov.insert_keep _)
      exact ⟨_, .shrLoanKeep hτ, .shrLoanOld rfl hf hallow'⟩
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact keep (Or.inl hins)
    · exact keep (Or.inr (Or.inl (hΓ.lftDead hdead)))
    · rcases hA γ hγ with hγ₂ | hdγ
      · rcases hcov γ hγ₂ with ⟨c, hc', hγc⟩ | ⟨c, hc', hγc⟩
        · have hsub : LftSubsumed Γ₂ F β := ⟨c, hc', .trans (hΓ.lftLe hle) hγc⟩
          obtain ⟨τ', hτ, hf⟩ := ih hwτ (by lcv_close) Γ₂ _ hΓ (pullUp_insert hA) F G
            (hcov.insert_drop hsub)
          exact ⟨τ', .shrLoanDrop hsub hτ, hf⟩
        · exact keep (Or.inr (Or.inr ⟨c, hc', .trans (hΓ.lftLe hle) hγc⟩))
      · exact keep (Or.inr (Or.inl (hdγ.leDead (hΓ.lftLe hle))))
  case fResBorrow =>
    intro _ _ _ _ _ β _ _ hv _ ih hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    obtain ⟨hpf, hwp, hwf⟩ := Ty.WellFormedL.resBorrow_iff.mp hw
    obtain ⟨m, hm, hf⟩ := ih (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hpf.symm, hwf, hwp⟩)
      (by lcv_close) Γ₂ A₂ hΓ hA F G hcov
    obtain ⟨p', rfl, hp⟩ := hm.inv_mutBorrow
    exact ⟨_, .resBorrow hp, .resBorrow rfl hf⟩
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ hv _ _ ihc ihf hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    obtain ⟨hpc, -, hwp, hwc, hwf⟩ := Ty.WellFormedL.resLoan_iff.mp hw
    obtain ⟨m, hm, hfm⟩ := ihc (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hpc, hwp, hwc⟩)
      (by lcv_close) Γ₂ A₂ hΓ hA F G hcov
    obtain ⟨c', rfl, hc'⟩ := hm.inv_mutBorrow
    obtain ⟨l, hl, hfl⟩ := ihf (Ty.WellFormedL.mutLoan_iff.mpr hwf) (by lcv_close) Γ₂ A₂ hΓ
      hA F G hcov
    obtain ⟨f', rfl, hf'⟩ := hl.inv_mutLoan
    exact ⟨_, .resLoan hc' hf', .resLoan rfl hfm hfl⟩
  case fAdt =>
    intro _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hlft hsel _ _ _ Γ₂ _ hΓ _ _ _ _
    exact ⟨_, .refl, .adt hv hd hlenα hlenτ (hlft.mono hΓ)
      (fun j hj hsj => (hsel j hj hsj).mono hΓ)⟩
  case fCons =>
    intro _ _ _ _ T _ n τs υs hv hd hlenτ hn hlenυ _ ih hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    have hwυ := (Ty.WellFormedL.cons_iff.mp hw).2.2
    obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := υs.length)
      (P := fun k y => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] y ∧
        Forgettable D Δ Γ₂ G _ y)
      (fun k hk => by
        obtain ⟨y, hy, hf⟩ := ih k hk (hwυ _ (List.getElem_mem hk)) (by lcv_close) Γ₂ A₂ hΓ
          hA F G hcov
        exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
    exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hP k (by omega) hk).1),
      .cons rfl hd hlenτ hn (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fStruct =>
    intro _ _ _ _ T T_d αs τs _ hv hd hlenα hlenτ hone hτf _ ih hex hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv hτf
    obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list
      (n := (T_d.fieldTypes 0 αs τs).length)
      (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
        SnapErasure D Γ₂ F (T_d.fieldTypes 0 αs τs)[k] y ∧ Forgettable D Δ Γ₂ G _ y)
      (fun k hk => by
        obtain ⟨y, hy, hf⟩ := ih k hk (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
          (by lcv_close) Γ₂ A₂ hΓ hA F G hcov
        exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
    have hlf : (T_d.fieldTypes 0 αs τs).length = (T_d.ctor 0).fields.length := by
      simp [TypeDecl.fieldTypes_eq_substDecl, Constructor.length_types]
    exact ⟨.cons T 0 τs ys,
      .unfold hd hone hex hlenα.symm hys.symm (fun k hk => (hP k (by omega) hk).1),
      .cons rfl hd hlenτ (by omega) (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fBot =>
    intro _ _ _ _ _ hv _ _ _ _ _ _ _ _ _
    exact ⟨_, .refl, .bot hv⟩
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ hv _ _ _ _ _ _ _ _ _
    exact ⟨_, .refl, .fnPtr hv⟩
  case fSymbolic =>
    intro _ _ _ _ _ _ hv _ _ _ _ _ _ _ _ _
    exact ⟨_, .refl, .symbolic hv⟩
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
    obtain ⟨τ₀, h₀, hf₀⟩ := ih₀ hr.2.1 (by lcv_close) Γ₂ A₂ hΓ hA F G hcov
    obtain ⟨τ₁, h₁, hf₁⟩ := ih₁ hr.2.2 (by lcv_close) Γ₂ A₂ hΓ hA F G hcov
    exact ⟨_, .ifThenElse h₀ h₁, .ifThenElse rfl hf₀ hf₁⟩
  case refl =>
      intros; intros; rename_i he₀ _ _ _ _
      subst he₀
      intro Γ₂ A₂ _ _ F G y' _ hE
      exact ⟨y', hE, .refl⟩
  case literalValue =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      subst he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      rw [hE.inv_lit]
      exact ⟨_, .refl, .literalValue he₀ rfl⟩
  case symbolicElim =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      subst he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      rw [hE.inv_lit]
      exact ⟨_, .refl, .symbolicElim he₀ rfl (by decide)⟩
  case symbolicSubtype =>
      intros; intros; rename_i he₀ he₁ _ ih _ _ _ _
      subst he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_symbolic]
      obtain ⟨l, hl, hs⟩ := ih (by simp) (by simp) (by simp [Ty.ClosedIn])
        (by simp [Ty.ClosedIn]) Γ₂ A₂ hΓ hA F G _ hcov .refl
      rw [hl.inv_lit] at hs
      exact ⟨_, .refl, .symbolicSubtype he₀ rfl (by decide) hs⟩
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [Ty.WellFormedL.ifThenElse_iff] at hw hw'
      obtain ⟨τ₀, τ₁, rfl, h₀, h₁⟩ := hE.inv_ifThenElse
      obtain ⟨x₀, hx₀, hs₀⟩ := ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1 Γ₂ A₂ hΓ hA F G _ hcov h₀
      obtain ⟨x₁, hx₁, hs₁⟩ := ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2 Γ₂ A₂ hΓ hA F G _ hcov h₁
      exact ⟨_, .ifThenElse hx₀ hx₁, .ifThenElse rfl rfl hs₀ hs₁⟩
  case mutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp _ _ ihc hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨-, -, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨-, -, hwc'⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw'
      obtain ⟨c'', rfl, hc''⟩ := hE.inv_mutBorrow
      have hle₂ := hΓ.lftLe hle
      obtain ⟨cx, hcx, hs⟩ := ihc hwc hwc' hc.2.2 hc'.2.2 Γ₂ _ hΓ (pullUp_filterLe hΓ hA)
        _ _ c'' (hcov.filterLe _) (hc''.lift hle₂)
      exact ⟨_, .mutBorrow hcx, .mutBorrow rfl rfl hle₂ (hp.mono hΓ) hs⟩
  case shrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hss _ _ _ _ _
      subst he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hE.inv_shrBorrow]
      exact ⟨_, .refl, .shrBorrow he₀ rfl (hΓ.lftLe hle) (hss.mono hΓ)⟩
  case mutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih (Ty.WellFormedL.mutLoan_iff.mp hw)
        (Ty.WellFormedL.mutLoan_iff.mp hw') hc.2 hc'.2 Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .mutLoan hx, .mutLoan rfl rfl (hΓ.lftLe hle) hs⟩
  case shrLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
      have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
      have hle₂ := hΓ.lftLe hle
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨_, .shrLoanKeep hx, .shrLoanOld rfl rfl hle₂ hs⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F G y'
          (hcov.insert_drop hsub) he
        obtain ⟨γ, hγ, hβγ⟩ := hsub
        exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle₂ hβγ⟩ hx, hs⟩
  case resBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ _ hf ihp _ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      have hβ₂ := hΓ.lftLe hβ
      obtain ⟨px, hpx, hs⟩ := ihp (Ty.WellFormedL.resBorrow_iff.mp hw).2.1
        (Ty.WellFormedL.resBorrow_iff.mp hw').2.1 hc.2.1 hc'.2.1 Γ₂ _ hΓ
        (pullUp_filterLe hΓ hA) _ _ p'' (hcov.filterLe _) (hp''.lift hβ₂)
      exact ⟨_, .resBorrow hpx, .resBorrow rfl rfl (hΓ.lftLe hα) hβ₂ hs (hf.mono hΓ)⟩
  case resBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd _ _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_mutBorrow
      exact ⟨_, .resBorrow hp'', .resBorrowActivate rfl rfl (by decide) (hΓ.lftDead hd)⟩
  case resBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      exact ⟨_, .mutBorrow hp'', .resBorrowRight rfl rfl⟩
  case resLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hr' := Ty.WellFormedL.resLoan_iff.mp hw'
      obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
      have hα₂ := hΓ.lftLe hα
      obtain ⟨cx, hcx, hsc⟩ := ihc hr.2.2.2.1 hr'.2.2.2.1 hc.2.2.1 hc'.2.2.1 Γ₂ _ hΓ
        (pullUp_filterLe hΓ hA) _ _ c'' (hcov.filterLe _) (hc''.lift hα₂)
      obtain ⟨fx, hfx, hsf⟩ := ihf hr.2.2.2.2 hr'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2
        Γ₂ A₂ hΓ hA F G f'' hcov hf''
      exact ⟨_, .resLoan hcx hfx,
        .resLoan rfl rfl hα₂ (hΓ.lftLe hβ) (hp.mono hΓ) hsc hsf⟩
  case resLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hcf hfg _ hw _ hc _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      obtain ⟨f'', rfl, hf''⟩ := hE.inv_mutLoan
      exact ⟨_, .resLoan .refl hf'', .resLoanActivate rfl rfl (by decide) (hΓ.lftDead hd)
        (hcf.trans (hf''.compat hD (hr.2.2.2.2.toWF hc.2.2.2.2))) (hfg.mono hΓ)⟩
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf _ hw' _ hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      have hr' := Ty.WellFormedL.resLoan_iff.mp hw'
      have hwT₁ := hr'.2.2.2.1.toWF hc'.2.2.1
      obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
      have hcc := hc''.compat hD hwT₁
      exact ⟨_, .mutLoan hf'', .resLoanDeadRight rfl rfl (by decide) (hΓ.lftDead hd)
        (hpc.trans hcc)
        (hcc.symm.trans (hcf.trans (hf''.compat hD (hr'.2.2.2.2.toWF hc'.2.2.2.2))))⟩
  case shrLoanSubsumed =>
      intros; intros; rename_i he₀ he₁ hβ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hle₂ := hΓ.lftLe hle
      obtain ⟨x', hx, hs⟩ := ih (Ty.WellFormedL.shrLoan_iff.mp hw) hw' hc.2 hc' Γ₂ A₂ hΓ hA F G
          y' hcov hE
      rcases hA _ hβ with hβ₂ | hd
      · rcases hcov _ hβ₂ with ⟨γ, hγ, hβγ⟩ | ⟨γ, hγ, hβγ⟩
        · exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle₂ hβγ⟩ hx, hs⟩
        · exact ⟨_, .shrLoanKeep hx, .shrLoanSubsumedOld rfl rfl (by decide) hγ (.trans hle₂ hβγ) hs⟩
      · exact ⟨_, .shrLoanKeep hx, .shrLoanDeadLeftOld rfl rfl (by decide) (hd.leDead hle₂) hs⟩
  case box =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_box
      obtain ⟨x', hx, hs⟩ := ih (Ty.WellFormedL.box_iff.mp hw)
        (Ty.WellFormedL.box_iff.mp hw') hc hc' Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .box hx, .box rfl rfl hs⟩
  case tuple =>
      intros; intros; rename_i τs τs' he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_tuple
      have hwτ := Ty.WellFormedL.tuple_iff.mp hw
      have hwτ' := Ty.WellFormedL.tuple_iff.mp hw'
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := τs.length)
        (P := fun i x => ∀ hi : i < τs.length, SnapErasure D Γ₂ F τs[i] x ∧
          Subtype D Δ Γ₂ G x (ys[i]'(by omega)))
        (fun i hi => by
          obtain ⟨x, hx, hs⟩ := ih i hi (hwτ _ (List.getElem_mem hi))
            (hwτ' _ (List.getElem_mem (by omega))) (hc _ (List.getElem_mem hi))
            (hc' _ (List.getElem_mem (by omega)))
            Γ₂ A₂ hΓ hA F G _ hcov (he i (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.tuple xs, .tuple hxs.symm (fun i hi => (hP i (by omega) hi).1),
        .tuple rfl rfl (by omega) (fun i hi => (hP i hi (by omega)).2)⟩
  case bot =>
      intros; intros; rename_i he₀ he₁ _ hcomp ihF hw _ hc _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_bot]
      obtain ⟨x', hx, hfx⟩ := ihF hw hc Γ₂ A₂ hΓ hA F G hcov
      exact ⟨x', hx, .botOld rfl rfl hfx (hcomp.trans (hx.compat hD (hw.toWF hc))) nofun⟩
  case mutBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead _ hpc hcv ihF hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨c'', rfl, hc''⟩ := hE.inv_mutBorrow
      obtain ⟨x', hx, hfx⟩ := ihF hw hc Γ₂ A₂ hΓ hA F G hcov
      have hwy := hw'.toWF hc'
      have hcc := hc''.compat hD (Ty.WellFormed.mutBorrow_iff.mp hwy).2.2.1
      exact ⟨x', hx, .mutBorrowDeadRightOld rfl rfl (by decide) (hΓ.lftDead hdead) hfx
        (hpc.trans hcc)
        ((hx.compat hD (hw.toWF hc)).symm.trans
          (hcv.trans ((SnapErasure.mutBorrow hc'').compat hD hwy)))⟩
  case shrBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead _ hcv ihF hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_shrBorrow]
      obtain ⟨x', hx, hfx⟩ := ihF hw hc Γ₂ A₂ hΓ hA F G hcov
      exact ⟨x', hx, .shrBorrowDeadRightOld rfl rfl (by decide) (hΓ.lftDead hdead) hfx
        ((hx.compat hD (hw.toWF hc)).symm.trans hcv)⟩
  case mutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨x', hx, hs⟩ := ih (Ty.WellFormedL.mutLoan_iff.mp hw) hw' hc.2 hc' Γ₂ A₂ hΓ hA F G
          y' hcov hE
      exact ⟨_, .mutLoan hx, .mutLoanDeadLeftOld rfl rfl (by decide) (hΓ.lftDead hdead) hs⟩
  case shrLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨x', hx, hs⟩ := ih (Ty.WellFormedL.shrLoan_iff.mp hw) hw' hc.2 hc' Γ₂ A₂ hΓ hA F G
          y' hcov hE
      exact ⟨_, .shrLoanKeep hx, .shrLoanDeadLeftOld rfl rfl (by decide) (hΓ.lftDead hdead) hs⟩
  case mutLoanRightForget =>
    /- The erasure pulled back along the premise and the forgettable erasure of
       the source are joined into a common erasure, below both. -/
    intros; intros; rename_i α τ τ' he₀ he₁ _ _ ih ihF hw hw' hc hc'
    subst he₀ he₁
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
    obtain ⟨τ₁, he₁, hs₁⟩ := he.transfer_kill hD α
      ((Ty.WellFormedL.mutLoan_iff.mp hw').toWF hc'.2)
    obtain ⟨x₁, hx₁, hs⟩ := ih hw (Ty.WellFormedL.mutLoan_iff.mp hw') hc hc'.2
      (Γ₂.killOpt α) A₂ (hΓ.kill α) (pullUp_kill α hA) F G τ₁ (hcov.kill α) he₁
    obtain ⟨x', hx', hs'⟩ := hx₁.transfer_unkill hD α (hw.toWF hc)
    obtain ⟨x₂, hx₂, hf₂⟩ := ihF hw hc Γ₂ A₂ hΓ hA F G hcov
    obtain ⟨x₃, h₁₃, h₂₃⟩ := hx'.join hx₂
    have hw₀ := hw.toWF hc
    have hx₃ := hx'.trans h₁₃
    rw [Finset.union_self] at hx₃
    have hfx : Forgettable D Δ Γ₂ G true x₃ :=
      .subtype (h₂₃.le hD (hx₂.wellFormed hD hw₀) Γ₂ G) hf₂
    exact ⟨x₃, hx₃, .mutLoanRightForgetOld rfl rfl (by decide)
      ((h₁₃.le hD (hx'.wellFormed hD hw₀) _ G).trans
        ((hs' G).trans (hs.trans (hs₁ G)))) hfx⟩
  case mutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih hw (Ty.WellFormedL.mutLoan_iff.mp hw') hc hc'.2 Γ₂ A₂ hΓ hA F G
          τ'' hcov he
      exact ⟨x', hx, .mutLoanRightOld rfl rfl hs⟩
  case shrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨x', hx, .shrLoanRightOld rfl rfl hs⟩
      · exact ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F G y'
          (hcov.insert_drop hsub) he
  case adt =>
      intros; intros
      rename_i Γ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα hlft hlenτ hargs ihargs
        hw hw' hc hc'
      subst he0 he1
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hlft₂ : ∀ i (hi : i < αs.length), LftComp Γ₂ (T_d.lftVariance i) αs[i] αs'[i] :=
        fun i hi => (hlft i hi).mono hΓ
      have hargs₂ : ∀ j (hj : j < τs.length),
          SubtypeMV D Δ Γ₂ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j] :=
        fun j hj => (hargs j hj).monoSE hΓ
      rcases hE.inv_adt with rfl | ⟨T_d', υs, hd', hone, hex, hlenα', rfl, hlen, he⟩
      · exact ⟨_, .refl, .adtOld rfl rfl hd hlenα hlft₂ hlenτ hargs₂⟩
      · obtain rfl := hd.unique hd'
        have hwa := Ty.WellFormedL.adt_iff.mp hw
        have hwa' := Ty.WellFormedL.adt_iff.mp hw'
        simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
        obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
        obtain rfl := hd.unique hd₁
        have hcons := hD.consistent hd
        have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
          refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
          simp only [List.getElem_map]
          exact (hargs j (by simpa using hj)).toShape
        have hok : SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenτd, by omega, hwa.2, hwa'.2, hshape, hc.2, hc'.2⟩
        have hokC : SubstWfOkC D T_d Δ τs τs' :=
          SubstWfOkC.of_positional hok
            (fun v hv => (hwa.2 v hv).toWF (hc.2 v hv))
            (fun v hv => (hwa'.2 v hv).toWF (hc'.2 v hv))
            hcons.2.2.2.2.2.1
        have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.2.1 hlenα hlft₂
        have hsub : ∀ {p : Variance} {f : Ty}, WfDeclTy D p T_d f →
            SubtypeV D Δ Γ₂ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
              (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
          fun hv => hv.variance.substDecl (fun a ha => hv.fnv a ha) hshape hlftB
            (TypeDecl.tyArg_bridge hcons.2.2.2.2.2.1 hlenτ hargs₂) hokC hv.wf hv.arity hv.noEmpty
        have hargsD : ∀ j (hj : j < T_d.typeVars.length),
            .covariant ≤ (T_d.typeVars[j]).variance →
            ∀ (F G : LftSet) (b' : Ty), SnapErasure D Γ₂ F (tyD T_d τs' j hj) b' →
            ∃ a', SnapErasure D Γ₂ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ₂ G a' b' := by
          intro j hj hle F G b' hE
          simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj,
            List.getElem?_eq_getElem (show j < τs.length by omega),
            List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some] at hE ⊢
          have hnc : T_d.tyVarVariance j ≠ .contravariant := by
            intro hq
            rw [TypeDecl.tyVarVariance_getElem hj] at hq
            rw [hq] at hle
            exact (Variance.le_elim hle).elim (fun h => nomatch h) (fun h => nomatch h)
          exact SubtypeMode.casesOn_imp_ne_shared
            (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j)
              (τs[j]'(by omega)) (τs'[j]'(by omega)))
            (ihargs j (by omega)) (TypeDecl.adtMode_ne_shared T_d j (by decide))
            (fun _ h => h (hwa.2 _ (List.getElem_mem _))
              (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem _))
              (hc'.2 _ (List.getElem_mem _)) hnc Γ₂ hΓ F G b' hE)
            (fun _ h => h (hwa.2 _ (List.getElem_mem _))
              (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem _))
              (hc'.2 _ (List.getElem_mem _)) hnc Γ₂ hΓ F G b' hE)
        have hn : 0 < T_d.constructors.length := by omega
        have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Ty),
            (T_d.fieldTypes 0 βs υs).length = (T_d.ctor 0).types.length := by
          simp [TypeDecl.fieldTypes_eq_substDecl]
        obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := (T_d.ctor 0).types.length)
          (P := fun k x => ∀ hk : k < (T_d.ctor 0).types.length,
            SnapErasure D Γ₂ F
              (((T_d.ctor 0).types[k]).substDecl T_d (αs.map LftVar.ofOpt) τs) x ∧
            Subtype D Δ Γ₂ G x (υs[k]'(by rw [← hlen, hlf]; exact hk)))
          (fun k hk => by
            have hv : WfDeclTy D .covariant T_d ((T_d.ctor 0).types[k]) :=
              ⟨(hD.wfVarianceCond hd).types (TypeDecl.ctor_mem hn) (List.getElem_mem hk),
                hD.ctor_wellFormed hd 0 (List.getElem_mem hk),
                hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk),
                hD.ctor_lftScoped hd 0 hex (List.getElem_mem hk),
                hD.ctor_fnVars hd 0 (List.getElem_mem hk)⟩
            obtain ⟨x, hx, hs⟩ := SnapErasure.pullback_substDecl hD hokC hlftB hsub hargsD
              (he k (by rw [hlf]; exact hk)) (by simp [TypeDecl.fieldTypes_eq_substDecl]) hv
              SnapErasure.subsumed_self G
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        refine ⟨.cons T 0 τs xs, .unfold hd hone hex (by omega) (by rw [hxs, hlf])
          (fun k hk => ?_), .cons rfl rfl hlenτ (fun j hj => ?_)
            (by rw [hxs, ← hlen, hlf]) (fun k hk => (hP k hk (by omega)).2)⟩
        · rw [hlf] at hk
          simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
          exact (hP k (by omega) hk).1
        · exact Compat.ofShapeRec (hwa.2 _ (List.getElem_mem hj))
            (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem hj))
            (hc'.2 _ (List.getElem_mem _)) (hargs j hj).toShape
  case cons =>
      intros; intros
      rename_i T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihυ hw hw' hc hc'
      subst he0 he1
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ := (Ty.WellFormedL.cons_iff.mp hw).2.2
      have hwυ' := (Ty.WellFormedL.cons_iff.mp hw').2.2
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hwυ' _ (List.getElem_mem (by omega))) (hc.2 _ (List.getElem_mem hk))
            (hc'.2 _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case variants | fnVariants =>
    intros; intros
    rename_i T T_d τs τs' V V' σ he0 he1 hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ hlen0
      hcomp ih hw hw' hc hc'
    subst he0 he1
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    obtain ⟨W', rfl, hlW, hnW, hlenW, heW⟩ := hE.inv_variants
    have hget : ∀ n υs, Variants.lookup V n = some υs → ∃ υs' ws',
        Variants.lookup V' n = some υs' ∧ Variants.lookup W' n = some ws' ∧
          υs.length = υs'.length ∧ υs'.length = ws'.length := by
      intro n υs h₀
      obtain ⟨υs', h₁⟩ := Option.ne_none_iff_exists'.mp
        (hnone n (show Variants.lookup V n ≠ none from fun e => by simp [e] at h₀))
      obtain ⟨ws', h₂⟩ := Option.ne_none_iff_exists'.mp
        (show Variants.lookup W' n ≠ none from fun e => by simp [(hnW n).mpr e] at h₁)
      exact ⟨υs', ws', h₁, h₂, hlenυ n υs υs' ⟨h₀, h₁⟩, hlenW n υs' ws' h₁ h₂⟩
    obtain ⟨W, hW, hnoneW, hPW⟩ := SnapErasure.exists_variants (V := V)
      (P := fun n k x => ∀ υs υs' ws', Variants.lookup V n = some υs →
        Variants.lookup V' n = some υs' → Variants.lookup W' n = some ws' →
        ∀ (hk : k < υs.length) (hk' : k < ws'.length),
          SnapErasure D Γ₂ F υs[k] x ∧ Subtype D Δ Γ₂ G x ws'[k])
      (fun n υs h₀ k hk => by
        obtain ⟨υs', ws', h₁, h₂, hl₁, hl₂⟩ := hget n υs h₀
        obtain ⟨x, hx, hs⟩ := ih n υs υs' ⟨h₀, h₁⟩ k hk (by omega)
          (hw.variants_field h₀ hk) (hw'.variants_field h₁ (by omega))
          (Ty.Closed.variants_field hc h₀ hk) (Ty.Closed.variants_field hc' h₁ (by omega))
          Γ₂ A₂ hΓ hA F G _ hcov (heW n υs' ws' h₁ h₂ k (by omega) (by omega))
        refine ⟨x, fun υs₁ υs₁' ws₁ e₀ e₁ e₂ _ _ => ?_⟩
        obtain rfl := Option.some.inj (h₀.symm.trans e₀)
        obtain rfl := Option.some.inj (h₁.symm.trans e₁)
        obtain rfl := Option.some.inj (h₂.symm.trans e₂)
        exact ⟨hx, hs⟩)
    have hW_some : ∀ n ws, Variants.lookup W n = some ws → ∃ υs, Variants.lookup V n = some υs :=
      fun n ws h => Option.ne_none_iff_exists'.mp fun e => by simp [(hnoneW n).mp e] at h
    refine ⟨.variants T τs W, .variants hW.symm hnoneW
      (fun n υs ws h₀ h₁ => (hPW n υs ws h₀ h₁).1.symm) (fun n υs ws h₀ h₁ k hk hk' => ?_),
      .variants rfl rfl hd hlenτ harity hargs (by omega) (by omega)
        (fun n hn e => ?_)
        (fun n ws ws' hn => ?_) (fun n ws ws' hn k hk hk' => ?_) hσ
        (fun n ws' hn => ?_) (fun n ws' hn k hk hk' => ?_)⟩
    · obtain ⟨υs', ws', e₁, e₂, hl₁, hl₂⟩ := hget n υs h₀
      exact ((hPW n υs ws h₀ h₁).2 k hk' υs υs' ws' h₀ e₁ e₂ hk (by omega)).1
    · obtain ⟨υs, h₀⟩ := hW_some n _ (Option.ne_none_iff_exists'.mp hn).choose_spec
      obtain ⟨υs', ws', h₁, h₂, -, -⟩ := hget n υs h₀
      simp [e] at h₂
    · obtain ⟨υs, h₀⟩ := hW_some n ws hn.1
      obtain ⟨υs', ws'', h₁, h₂, hl₁, hl₂⟩ := hget n υs h₀
      obtain rfl := Option.some.inj (hn.2.symm.trans h₂)
      rw [(hPW n υs ws h₀ hn.1).1]
      omega
    · obtain ⟨υs, h₀⟩ := hW_some n ws hn.1
      obtain ⟨υs', ws'', h₁, h₂, hl₁, hl₂⟩ := hget n υs h₀
      obtain rfl := Option.some.inj (hn.2.symm.trans h₂)
      have hl := (hPW n υs ws h₀ hn.1).1
      exact ((hPW n υs ws h₀ hn.1).2 k hk υs υs' ws' h₀ h₁ h₂ (by omega) hk').2
    · obtain ⟨υs', h₁⟩ := Option.ne_none_iff_exists'.mp
        (show Variants.lookup V' n ≠ none from fun e => by simp [(hnW n).mp e] at hn)
      have h₀ : Variants.lookup V n = none := (hnoneW n).mpr hn.1
      rw [← hlenW n υs' ws' h₁ hn.2]
      exact hlen0 n υs' ⟨h₀, h₁⟩
    · obtain ⟨υs', h₁⟩ := Option.ne_none_iff_exists'.mp
        (show Variants.lookup V' n ≠ none from fun e => by simp [(hnW n).mp e] at hn)
      have h₀ : Variants.lookup V n = none := (hnoneW n).mpr hn.1
      have hl := hlenW n υs' ws' h₁ hn.2
      exact .trans (hcomp n υs' ⟨h₀, h₁⟩ k (by omega) hk')
        (SnapErasure.compat hD (heW n υs' ws' h₁ hn.2 k (by omega) hk)
          ((hw'.variants_field h₁ (by omega)).toWF (Ty.Closed.variants_field hc' h₁ (by omega))))
  case consVariants | fnConsVariants =>
    intros; intros
    rename_i T T_d n τs υs V he0 he1 hd hV hn hnone _ _ _ _
    subst he0 he1
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    obtain ⟨W', rfl, hlW, hnW, hlenW, heW⟩ := hE.inv_variants
    obtain ⟨ws', h₂⟩ := Option.ne_none_iff_exists'.mp
      (show Variants.lookup W' n ≠ none from fun e => by simp [(hnW n).mpr e] at hn)
    have hl := hlenW n υs ws' hn h₂
    exact ⟨.cons T n τs ws', .cons hl (fun k hk => heW n υs ws' hn h₂ k hk (by omega)),
      .consVariants rfl rfl hd (by omega) h₂ (fun n' hn' => (hnW n').mp (hnone n' hn'))⟩
  case variantsCons | fnVariantsCons =>
    intros; intros
    rename_i T T_d n τs τs' υs υs' V he0 he1 hd hV hlenτ hargs hn hnone hlenυ _ ih hw hw' hc hc'
    subst he0 he1
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
    have hwυ' := (Ty.WellFormedL.cons_iff.mp hw').2.2
    have hcυ' : ∀ υ ∈ υs', υ.Closed := by
      have hc₂ := hc'
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc₂
      exact hc₂.2
    obtain ⟨W, hW, hnoneW, hPW⟩ := SnapErasure.exists_variants (V := V)
      (P := fun _ k x => ∀ (hk : k < υs.length) (hk' : k < ys.length),
        SnapErasure D Γ₂ F υs[k] x ∧ Subtype D Δ Γ₂ G x ys[k])
      (fun m ws h₀ k hk => by
        obtain ⟨rfl, rfl⟩ := Variants.eq_of_lookup_singleton hn hnone h₀
        obtain ⟨x, hx, hs⟩ := ih k hk (hw.variants_field h₀ hk)
          (hwυ' _ (List.getElem_mem (by omega))) (Ty.Closed.variants_field hc h₀ hk)
          (hcυ' _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
        exact ⟨x, fun _ _ => ⟨hx, hs⟩⟩)
    obtain ⟨xs, hxs⟩ := Option.ne_none_iff_exists'.mp
      (show Variants.lookup W n ≠ none from fun e => by simp [(hnoneW n).mpr e] at hn)
    obtain ⟨hlx, hPx⟩ := hPW n υs xs hn hxs
    refine ⟨.variants T τs W, .variants hW.symm hnoneW
        (fun m ws ws' h₀ h₁ => (hPW m ws ws' h₀ h₁).1.symm)
        (fun m ws ws' h₀ h₁ k hk hk' => ?_),
      .variantsCons rfl rfl hd (by omega) hlenτ hargs hxs (fun m hm => ?_) (by omega)
        (fun k hk => (hPx k hk (by omega) (by omega)).2)⟩
    · obtain ⟨rfl, rfl⟩ := Variants.eq_of_lookup_singleton hn hnone h₀
      obtain rfl := Option.some.inj (hxs.symm.trans h₁)
      exact (hPx k hk' hk (by omega)).1
    · exact (hnoneW m).mp (hnone m hm)
  case variantsAdt | fnVariantsAdt =>
    intros; intros
    rename_i T T_d αs' τs τs' V σ he0 he1 hd hα hlenτ harity hargs hV hex hσ hlen _ ih hw hw' hc hc'
    subst he0 he1 hσ
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    have hwadt := hw'.toLayout hc'
    have hτc : Tys.ClosedIn [] τs' := by
      have hc₂ := hc'
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc₂
      simpa [Tys.LC_iff] using hc₂.2
    have hfw : ∀ n k (hk : k < (T_d.ctor n).fields.length),
        (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).WellFormedL D Δ ∧
          (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).ClosedIn [] := by
      intro n k hk
      have hk₀ : k < (T_d.fieldTypes n αs' τs').length := by
        rw [TypeDecl.length_fieldTypes]
        exact hk
      rw [← TypeDecl.getElem_fieldTypes hk₀ hk]
      exact ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk₀ hτc,
        (TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk₀).closed _⟩
    rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, -, -, rfl, hlen', he⟩
    · obtain ⟨W, hW, hnoneW, hPW⟩ := SnapErasure.exists_variants (V := V)
        (P := fun n k x => ∀ υs, Variants.lookup V n = some υs →
          ∀ (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
            SnapErasure D Γ₂ F υs[k] x ∧
              Subtype D Δ Γ₂ G x (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]))
        (fun n υs h₀ k hk => by
          have hl := hlen n υs h₀
          obtain ⟨x, hx, hs⟩ := ih n υs h₀ k hk (by omega)
            (hw.variants_field h₀ hk) (hfw n k (by omega)).1
            (Ty.Closed.variants_field hc h₀ hk) (hfw n k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov .refl
          refine ⟨x, fun υs₁ e₀ _ _ => ?_⟩
          obtain rfl := Option.some.inj (h₀.symm.trans e₀)
          exact ⟨hx, hs⟩)
      have hW_some : ∀ n ws, Variants.lookup W n = some ws →
          ∃ υs, Variants.lookup V n = some υs :=
        fun n ws h => Option.ne_none_iff_exists'.mp fun e => by simp [(hnoneW n).mp e] at h
      refine ⟨.variants T τs W, .variants hW.symm hnoneW
        (fun n υs ws h₀ h₁ => (hPW n υs ws h₀ h₁).1.symm)
        (fun n υs ws h₀ h₁ k hk hk' => ((hPW n υs ws h₀ h₁).2 k hk' υs h₀ hk
          (by have := hlen n υs h₀; omega)).1),
        .variantsAdt rfl rfl hd hα hlenτ harity hargs (by omega) (fun n ws h₁ => ?_)
          rfl (fun n ws h₁ => ?_)
          (fun n ws h₁ k hk hk' => ?_)⟩
      · obtain ⟨υs, h₀⟩ := hW_some n ws h₁
        exact hex n υs h₀
      · obtain ⟨υs, h₀⟩ := hW_some n ws h₁
        rw [(hPW n υs ws h₀ h₁).1]
        exact hlen n υs h₀
      · obtain ⟨υs, h₀⟩ := hW_some n ws h₁
        have hl := (hPW n υs ws h₀ h₁).1
        exact ((hPW n υs ws h₀ h₁).2 k hk υs h₀ (by omega) hk').2
    · /- The target ADT is a structure unfolded by its erasure to `cons T 0 τs' ys`; the
         erased source is the singleton set of the variant `0` (Subtype-Variants-Cons) or
         the empty set (Subtype-Variants, then Subtype-Variants-Cons). -/
      obtain rfl := hd.unique hd'
      have hlys : ys.length = (T_d.ctor 0).fields.length := by
        rw [← hlen', TypeDecl.length_fieldTypes]
      have hfe : ∀ k (hk : k < (T_d.ctor 0).fields.length),
          SnapErasure D Γ₂ F (Ty.subst (T_d.substParams αs' τs') (T_d.ctor 0).fields[k]) ys[k] := by
        intro k hk
        have hk₀ : k < (T_d.fieldTypes 0 αs' τs').length := by
          rw [TypeDecl.length_fieldTypes]
          exact hk
        have hek := he k hk₀
        rwa [TypeDecl.getElem_fieldTypes hk₀ hk] at hek
      have hV1 : V.length = 1 := hV.trans hone
      have hidx : ∀ n υs, Variants.lookup V n = some υs → n = 0 := by
        intro n υs h₀
        have := Variants.lt_length_of_lookup h₀
        omega
      have hkys : ∀ n υs, Variants.lookup V n = some υs → υs.length = ys.length := by
        intro n υs h₀
        obtain rfl := hidx n υs h₀
        rw [hlen 0 υs h₀, hlys]
      obtain ⟨W, hW, hnoneW, hPW⟩ := SnapErasure.exists_variants (V := V)
        (P := fun n k x => ∀ υs, Variants.lookup V n = some υs →
          ∀ (hk : k < υs.length) (hk' : k < ys.length),
            SnapErasure D Γ₂ F υs[k] x ∧ Subtype D Δ Γ₂ G x ys[k])
        (fun n υs h₀ k hk => by
          obtain rfl := hidx n υs h₀
          have hl := hlen 0 υs h₀
          obtain ⟨x, hx, hs⟩ := ih 0 υs h₀ k hk (by omega)
            (hw.variants_field h₀ hk) (hfw 0 k (by omega)).1
            (Ty.Closed.variants_field hc h₀ hk) (hfw 0 k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov (hfe k (by omega))
          refine ⟨x, fun υs₁ e₀ _ _ => ?_⟩
          obtain rfl := Option.some.inj (h₀.symm.trans e₀)
          exact ⟨hx, hs⟩)
      have hW_some : ∀ n ws, Variants.lookup W n = some ws →
          ∃ υs, Variants.lookup V n = some υs :=
        fun n ws h => Option.ne_none_iff_exists'.mp fun e => by simp [(hnoneW n).mp e] at h
      have hnoneW' : ∀ n', n' ≠ 0 → Variants.lookup W n' = none := by
        intro n' hn'
        cases hx : Variants.lookup W n' with
        | none => rfl
        | some _ =>
            have := Variants.lt_length_of_lookup hx
            omega
      refine ⟨.variants T τs W, .variants hW.symm hnoneW
        (fun n υs ws h₀ h₁ => (hPW n υs ws h₀ h₁).1.symm)
        (fun n υs ws h₀ h₁ k hk hk' => ((hPW n υs ws h₀ h₁).2 k hk' υs h₀ hk
          (by have := hkys n υs h₀; omega)).1), ?_⟩
      cases hW0 : Variants.lookup W 0 with
      | some xs =>
          obtain ⟨υs, h₀⟩ := hW_some 0 xs hW0
          obtain ⟨hlx, hPx⟩ := hPW 0 υs xs h₀ hW0
          have hl := hkys 0 υs h₀
          exact .variantsCons rfl rfl hd (by omega) hlenτ hargs hW0 hnoneW' (by omega)
            (fun k hk => (hPx k hk υs h₀ (by omega) (by omega)).2)
      | none =>
          /- `W` is empty: `T⟨τs⟩.{} ≤ T⟨τs'⟩.{C_0 ys} ≤ T.C_0⟨τs'⟩ ys` (Subtype-Variants:
             the new variant only needs its layout; then Subtype-Variants-Cons). -/
          have hWe : ∀ n, Variants.lookup W n = none := by
            intro n
            by_cases hn0 : n = 0
            · subst hn0
              exact hW0
            · exact hnoneW' n hn0
          have hlkY : ∀ n υs', Variants.lookup [some ys] n = some υs' → n = 0 ∧ υs' = ys := by
            intro n υs' h
            cases n with
            | zero => exact ⟨rfl, (Option.some.inj (by simpa [Variants.lookup] using h)).symm⟩
            | succ n => simp [Variants.lookup] at h
          have hwτ' : ∀ v ∈ τs', v.WellFormedLayout D Δ :=
            (Ty.WellFormedLayout.adt_iff.mp hwadt).2.1
          have hwF := fun k hk =>
            SnapErasure.compat hD (hfe k hk) ((hfw 0 k hk).1.toWF (hfw 0 k hk).2)
          refine SubtypeM.trans (τ₁ := .variants T τs' [some ys])
            (.variants rfl rfl hd hlenτ harity hargs (by simp [hW, hV1]) (by simp [hone])
              (fun n h => absurd (hWe n) h) (fun n υs υs' h => absurd h.1 (by simp [hWe n]))
              (fun n υs υs' h => absurd h.1 (by simp [hWe n])) rfl
              (fun n υs' h => ?_) (fun n υs' h k hk hk' => ?_))
            (.variantsCons rfl rfl hd (by simp [hone]) rfl (fun _ _ => .refl)
              (n := 0) (by simp [Variants.lookup]) (fun n' hn' => ?_) rfl (fun _ _ => .refl))
          · obtain ⟨rfl, rfl⟩ := hlkY n υs' h.2
            exact hlys
          · obtain ⟨rfl, rfl⟩ := hlkY n υs' h.2
            have hk₀ : k < (T_d.fieldTypes 0 T_d.emptyLftArgs τs').length := by
              rw [TypeDecl.length_fieldTypes]
              exact hk'
            have hk₁ : k < (T_d.fieldTypes 0 αs' τs').length := by
              rw [TypeDecl.length_fieldTypes]
              exact hk'
            have hc := TypeDecl.fieldTypes_compat_of_args hD hd harity.symm rfl hwτ' hwτ'
              (fun _ _ => .refl) k hk₀ hk₁
            rw [TypeDecl.getElem_fieldTypes hk₀ hk', TypeDecl.getElem_fieldTypes hk₁ hk'] at hc
            exact hc.trans (hwF k hk')
          · cases n' with
            | zero => exact absurd rfl hn'
            | succ n' => simp [Variants.lookup]
  case fVariants =>
    intro _ _ ins _ T _ τs V hv hd hlenτ hV hlen _ ih hw hc Γ₂ A₂ hΓ hA F G hcov
    subst hv
    obtain ⟨W, hW, hnoneW, hPW⟩ := SnapErasure.exists_variants (V := V)
      (P := fun n k y => ∀ υs, Variants.lookup V n = some υs → ∀ hk : k < υs.length,
        SnapErasure D Γ₂ F υs[k] y ∧ Forgettable D Δ Γ₂ G ins y)
      (fun n υs h₀ k hk => by
        obtain ⟨y, hy, hf⟩ := ih n υs h₀ k hk (hw.variants_field h₀ hk)
            (Ty.Closed.variants_field hc h₀ hk)
          Γ₂ A₂ hΓ hA F G hcov
        refine ⟨y, fun υs₁ e₀ _ => ?_⟩
        obtain rfl := Option.some.inj (h₀.symm.trans e₀)
        exact ⟨hy, hf⟩)
    have hW_some : ∀ n ws, Variants.lookup W n = some ws → ∃ υs, Variants.lookup V n = some υs :=
      fun n ws h => Option.ne_none_iff_exists'.mp fun e => by simp [(hnoneW n).mp e] at h
    refine ⟨.variants T τs W, .variants hW.symm hnoneW
      (fun n υs ws h₀ h₁ => (hPW n υs ws h₀ h₁).1.symm)
      (fun n υs ws h₀ h₁ k hk hk' => ((hPW n υs ws h₀ h₁).2 k hk' υs h₀ hk).1),
      .variants rfl hd hlenτ (by omega) (fun n ws h₁ => ?_) (fun n ws h₁ k hk => ?_)⟩
    · obtain ⟨υs, h₀⟩ := hW_some n ws h₁
      rw [(hPW n υs ws h₀ h₁).1]
      exact hlen n υs h₀
    · obtain ⟨υs, h₀⟩ := hW_some n ws h₁
      have hl := (hPW n υs ws h₀ h₁).1
      exact ((hPW n υs ws h₀ h₁).2 k hk υs h₀ (by omega)).2
  case consAdt =>
    intros; intros
    rename_i T T_d n αs' τs τs' υs τf he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ harity hex
      hw hw' hc hc'
    subst he0 he1 hfields
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    have hwυ := (Ty.WellFormedL.cons_iff.mp hw).2.2
    have hwadt := hw'.toLayout hc'
    have hwadtW := hw'.toWF hc'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    have hfw : ∀ k (hk : k < (T_d.fieldTypes n αs' τs').length),
        ((T_d.fieldTypes n αs' τs')[k]).WellFormedL D Δ ∧
          ((T_d.fieldTypes n αs' τs')[k]).ClosedIn [] := fun k hk =>
      ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk,
        (TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _⟩
    rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, hex, hlenα', rfl, hlen, he⟩
    · obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x ((T_d.fieldTypes n αs' τs')[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov .refl
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .consAdtOld rfl rfl hd hlenα hlenτ hargs hn rfl (by omega)
          (fun k hk => (hP k hk (by omega)).2) (by simpa using harity) hex⟩
    · obtain rfl := hd.unique hd'
      obtain rfl : n = 0 := by omega
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case adtStruct =>
      intros; intros
      rename_i T T_d αs τs τs' υs τf he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ harity hex
        hw hw' hc hc'
      subst he0 he1 hf
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ' := (Ty.WellFormedL.cons_iff.mp hw').2.2
      have hwadt := hw.toLayout hc
      have hwadtW := hw.toWF hc
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k x => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D Γ₂ F (T_d.fieldTypes 0 αs τs)[k] x ∧
          Subtype D Δ Γ₂ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
            (hwυ' _ (List.getElem_mem (by omega)))
            ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _)
            (hc'.2 _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs,
        .unfold hd hone hex hlenα hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fnPtr =>
      intros; intros
      rename_i hγ hΓ_fb he₀ he₁ hlen hfr hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hin hout
        _ _ _ _ _ _
      obtain ⟨_, _, _, hw₁⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hw₁] at hE
      rw [hE.inv_fnPtr, ← hw₁]
      exact ⟨_, .refl,
        (SubtypeM.fnPtrOld (Α := G) hγ hΓ_fb he₀ he₁ hlen hfr hC'cl hΓ' hδ hΓ₃ hιlen
            hιlive
          hCcl hsat hin hout).mono hΓ⟩
  case covariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      intro _ Γ₂ hΓ F G b' hE
      exact ih hw hw' hc hc' Γ₂ ∅ hΓ (by simp) F G b' LftCovers.empty hE
  case contravariant =>
      intros; intros
      intro hq
      exact absurd rfl hq
  case invariant =>
      intros; intros; rename_i ih _ hw hw' hc hc'
      intro _ Γ₂ hΓ F G b' hE
      exact ih hw hw' hc hc' Γ₂ ∅ hΓ (by simp) F G b' LftCovers.empty hE
  case fnRefl =>
      intros; intros; rename_i he₀ _ _ _ _
      subst he₀
      intro Γ₂ A₂ _ _ F G y' _ hE
      exact ⟨y', hE, .refl⟩
  case fnLiteralValue =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      subst he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      rw [hE.inv_lit]
      exact ⟨_, .refl, .literalValue he₀ rfl⟩
  case fnMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp _ _ ihc hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨-, -, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨-, -, hwc'⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw'
      obtain ⟨c'', rfl, hc''⟩ := hE.inv_mutBorrow
      have hle₂ := hΓ.lftLe hle
      obtain ⟨cx, hcx, hs⟩ := ihc hwc hwc' hc.2.2 hc'.2.2 Γ₂ _ hΓ (pullUp_filterLe hΓ hA)
        _ _ c'' (hcov.filterLe _) (hc''.lift hle₂)
      exact ⟨_, .mutBorrow hcx, .mutBorrow rfl rfl hle₂ (hp.fnptr_toRegular.mono hΓ) hs⟩
  case fnShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hss _ _ _ _ _
      subst he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hE.inv_shrBorrow]
      exact ⟨_, .refl, .shrBorrow he₀ rfl (hΓ.lftLe hle) ((SubtypeM.mode_mono hss trivial).mono hΓ)⟩
  case fnMutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih (Ty.WellFormedL.mutLoan_iff.mp hw)
        (Ty.WellFormedL.mutLoan_iff.mp hw') hc.2 hc'.2 Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .mutLoan hx, .mutLoan rfl rfl (hΓ.lftLe hle) hs⟩
  case fnShrLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ := Ty.WellFormedL.shrLoan_iff.mp hw
      have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
      have hle₂ := hΓ.lftLe hle
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨_, .shrLoanKeep hx, .shrLoanOld rfl rfl hle₂ hs⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F G y'
          (hcov.insert_drop hsub) he
        obtain ⟨γ, hγ, hβγ⟩ := hsub
        exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle₂ hβγ⟩ hx, hs⟩
  case fnResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ _ hf ihp _ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      have hβ₂ := hΓ.lftLe hβ
      obtain ⟨px, hpx, hs⟩ := ihp (Ty.WellFormedL.resBorrow_iff.mp hw).2.1
        (Ty.WellFormedL.resBorrow_iff.mp hw').2.1 hc.2.1 hc'.2.1 Γ₂ _ hΓ
        (pullUp_filterLe hΓ hA) _ _ p'' (hcov.filterLe _) (hp''.lift hβ₂)
      exact ⟨_, .resBorrow hpx, .resBorrow rfl rfl (hΓ.lftLe hα) hβ₂ hs (hf.fnptr_toRegular.mono
          hΓ)⟩
  case fnResBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      subst he₀ he₁
      intro Γ₂ A₂ _ _ F G y' _ hE
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      exact ⟨_, .mutBorrow hp'', .resBorrowRight rfl rfl⟩
  case fnResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hr' := Ty.WellFormedL.resLoan_iff.mp hw'
      obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
      have hα₂ := hΓ.lftLe hα
      obtain ⟨cx, hcx, hsc⟩ := ihc hr.2.2.2.1 hr'.2.2.2.1 hc.2.2.1 hc'.2.2.1 Γ₂ _ hΓ
        (pullUp_filterLe hΓ hA) _ _ c'' (hcov.filterLe _) (hc''.lift hα₂)
      obtain ⟨fx, hfx, hsf⟩ := ihf hr.2.2.2.2 hr'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2
        Γ₂ A₂ hΓ hA F G f'' hcov hf''
      exact ⟨_, .resLoan hcx hfx,
        .resLoan rfl rfl hα₂ (hΓ.lftLe hβ) (hp.fnptr_toRegular.mono hΓ) hsc hsf⟩
  case fnBox =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_box
      obtain ⟨x', hx, hs⟩ := ih (Ty.WellFormedL.box_iff.mp hw)
        (Ty.WellFormedL.box_iff.mp hw') hc hc' Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .box hx, .box rfl rfl hs⟩
  case fnTuple =>
      intros; intros; rename_i τs τs' he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_tuple
      have hwτ := Ty.WellFormedL.tuple_iff.mp hw
      have hwτ' := Ty.WellFormedL.tuple_iff.mp hw'
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := τs.length)
        (P := fun i x => ∀ hi : i < τs.length, SnapErasure D Γ₂ F τs[i] x ∧
          Subtype D Δ Γ₂ G x (ys[i]'(by omega)))
        (fun i hi => by
          obtain ⟨x, hx, hs⟩ := ih i hi (hwτ _ (List.getElem_mem hi))
            (hwτ' _ (List.getElem_mem (by omega))) (hc _ (List.getElem_mem hi))
            (hc' _ (List.getElem_mem (by omega)))
            Γ₂ A₂ hΓ hA F G _ hcov (he i (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.tuple xs, .tuple hxs.symm (fun i hi => (hP i (by omega) hi).1),
        .tuple rfl rfl (by omega) (fun i hi => (hP i hi (by omega)).2)⟩
  case fnBot =>
      intros; intros; rename_i he₀ he₁ _ hcomp _ ihF hw _ hc _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_bot]
      obtain ⟨x', hx, hfx⟩ := ihF hw hc Γ₂ A₂ hΓ hA F G hcov
      exact ⟨x', hx, .botOld rfl rfl hfx (hcomp.trans (hx.compat hD (hw.toWF hc))) nofun⟩
  case fnMutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih hw (Ty.WellFormedL.mutLoan_iff.mp hw') hc hc'.2 Γ₂ A₂ hΓ hA F G
          τ'' hcov he
      exact ⟨x', hx, .mutLoanRightOld rfl rfl hs⟩
  case fnShrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ' := Ty.WellFormedL.shrLoan_iff.mp hw'
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨x', hx, .shrLoanRightOld rfl rfl hs⟩
      · exact ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F G y'
          (hcov.insert_drop hsub) he
  case fnAdt =>
      intros; intros
      rename_i Γ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα hlft hlenτ hargs ihargs
        hw hw' hc hc'
      subst he0 he1
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hlft₂ : ∀ i (hi : i < αs.length), LftComp Γ₂ (T_d.lftVariance i) αs[i] αs'[i] :=
        fun i hi => (hlft i hi).mono hΓ
      have hargs₂ : ∀ j (hj : j < τs.length),
          SubtypeMV D Δ Γ₂ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j] :=
        fun j hj => ((hargs j hj).monoSE hΓ).mode_mono (by rw [TypeDecl.adtMode_fnptr]; trivial)
      rcases hE.inv_adt with rfl | ⟨T_d', υs, hd', hone, hex, hlenα', rfl, hlen, he⟩
      · exact ⟨_, .refl, .adtOld rfl rfl hd hlenα hlft₂ hlenτ hargs₂⟩
      · obtain rfl := hd.unique hd'
        have hwa := Ty.WellFormedL.adt_iff.mp hw
        have hwa' := Ty.WellFormedL.adt_iff.mp hw'
        simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
        obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
        obtain rfl := hd.unique hd₁
        have hcons := hD.consistent hd
        have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
          refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
          simp only [List.getElem_map]
          exact (hargs j (by simpa using hj)).toShape
        have hok : SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenτd, by omega, hwa.2, hwa'.2, hshape, hc.2, hc'.2⟩
        have hokC : SubstWfOkC D T_d Δ τs τs' :=
          SubstWfOkC.of_positional hok
            (fun v hv => (hwa.2 v hv).toWF (hc.2 v hv))
            (fun v hv => (hwa'.2 v hv).toWF (hc'.2 v hv))
            hcons.2.2.2.2.2.1
        have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.2.1 hlenα hlft₂
        have hsub : ∀ {p : Variance} {f : Ty}, WfDeclTy D p T_d f →
            SubtypeV D Δ Γ₂ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
              (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
          fun hv => hv.variance.substDecl (fun a ha => hv.fnv a ha) hshape hlftB
            (TypeDecl.tyArg_bridge hcons.2.2.2.2.2.1 hlenτ hargs₂) hokC hv.wf hv.arity hv.noEmpty
        have hargsD : ∀ j (hj : j < T_d.typeVars.length),
            .covariant ≤ (T_d.typeVars[j]).variance →
            ∀ (F G : LftSet) (b' : Ty), SnapErasure D Γ₂ F (tyD T_d τs' j hj) b' →
            ∃ a', SnapErasure D Γ₂ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ₂ G a' b' := by
          intro j hj hle F G b' hE
          simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj,
            List.getElem?_eq_getElem (show j < τs.length by omega),
            List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some] at hE ⊢
          have hnc : T_d.tyVarVariance j ≠ .contravariant := by
            intro hq
            rw [TypeDecl.tyVarVariance_getElem hj] at hq
            rw [hq] at hle
            exact (Variance.le_elim hle).elim (fun h => nomatch h) (fun h => nomatch h)
          exact SubtypeMode.casesOn_imp_ne_shared
            (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance j)
              (τs[j]'(by omega)) (τs'[j]'(by omega)))
            (ihargs j (by omega)) (TypeDecl.adtMode_ne_shared T_d j (by decide))
            (fun _ h => h (hwa.2 _ (List.getElem_mem _))
              (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem _))
              (hc'.2 _ (List.getElem_mem _)) hnc Γ₂ hΓ F G b' hE)
            (fun _ h => h (hwa.2 _ (List.getElem_mem _))
              (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem _))
              (hc'.2 _ (List.getElem_mem _)) hnc Γ₂ hΓ F G b' hE)
        have hn : 0 < T_d.constructors.length := by omega
        have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Ty),
            (T_d.fieldTypes 0 βs υs).length = (T_d.ctor 0).types.length := by
          simp [TypeDecl.fieldTypes_eq_substDecl]
        obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := (T_d.ctor 0).types.length)
          (P := fun k x => ∀ hk : k < (T_d.ctor 0).types.length,
            SnapErasure D Γ₂ F
              (((T_d.ctor 0).types[k]).substDecl T_d (αs.map LftVar.ofOpt) τs) x ∧
            Subtype D Δ Γ₂ G x (υs[k]'(by rw [← hlen, hlf]; exact hk)))
          (fun k hk => by
            have hv : WfDeclTy D .covariant T_d ((T_d.ctor 0).types[k]) :=
              ⟨(hD.wfVarianceCond hd).types (TypeDecl.ctor_mem hn) (List.getElem_mem hk),
                hD.ctor_wellFormed hd 0 (List.getElem_mem hk),
                hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk),
                hD.ctor_lftScoped hd 0 hex (List.getElem_mem hk),
                hD.ctor_fnVars hd 0 (List.getElem_mem hk)⟩
            obtain ⟨x, hx, hs⟩ := SnapErasure.pullback_substDecl hD hokC hlftB hsub hargsD
              (he k (by rw [hlf]; exact hk)) (by simp [TypeDecl.fieldTypes_eq_substDecl]) hv
              SnapErasure.subsumed_self G
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        refine ⟨.cons T 0 τs xs, .unfold hd hone hex (by omega) (by rw [hxs, hlf])
          (fun k hk => ?_), .cons rfl rfl hlenτ (fun j hj => ?_)
            (by rw [hxs, ← hlen, hlf]) (fun k hk => (hP k hk (by omega)).2)⟩
        · rw [hlf] at hk
          simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
          exact (hP k (by omega) hk).1
        · exact Compat.ofShapeRec (hwa.2 _ (List.getElem_mem hj))
            (hwa'.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem hj))
            (hc'.2 _ (List.getElem_mem _)) (hargs j hj).toShape
  case fnCons =>
      intros; intros
      rename_i T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihυ hw hw' hc hc'
      subst he0 he1
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ := (Ty.WellFormedL.cons_iff.mp hw).2.2
      have hwυ' := (Ty.WellFormedL.cons_iff.mp hw').2.2
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hwυ' _ (List.getElem_mem (by omega))) (hc.2 _ (List.getElem_mem hk))
            (hc'.2 _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fnConsAdt =>
    intros; intros
    rename_i T T_d n αs' τs τs' υs τf he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ harity hex
      hw hw' hc hc'
    subst he0 he1 hfields
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    have hwυ := (Ty.WellFormedL.cons_iff.mp hw).2.2
    have hwadt := hw'.toLayout hc'
    have hwadtW := hw'.toWF hc'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    have hfw : ∀ k (hk : k < (T_d.fieldTypes n αs' τs').length),
        ((T_d.fieldTypes n αs' τs')[k]).WellFormedL D Δ ∧
          ((T_d.fieldTypes n αs' τs')[k]).ClosedIn [] := fun k hk =>
      ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk,
        (TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _⟩
    rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, hex, hlenα', rfl, hlen, he⟩
    · obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x ((T_d.fieldTypes n αs' τs')[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov .refl
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .consAdtOld rfl rfl hd hlenα hlenτ hargs hn rfl (by omega)
          (fun k hk => (hP k hk (by omega)).2) (by simpa using harity) hex⟩
    · obtain rfl := hd.unique hd'
      obtain rfl : n = 0 := by omega
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fnAdtStruct =>
      intros; intros
      rename_i T T_d αs τs τs' υs τf he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ harity hex
        hw hw' hc hc'
      subst he0 he1 hf
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ' := (Ty.WellFormedL.cons_iff.mp hw').2.2
      have hwadt := hw.toLayout hc
      have hwadtW := hw.toWF hc
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k x => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D Γ₂ F (T_d.fieldTypes 0 αs τs)[k] x ∧
          Subtype D Δ Γ₂ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
            (hwυ' _ (List.getElem_mem (by omega)))
            ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _)
            (hc'.2 _ (List.getElem_mem (by omega))) Γ₂ A₂ hΓ hA F G _ hcov (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs,
        .unfold hd hone hex hlenα hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fnFnPtr =>
      intros; intros
      rename_i hγ hΓ_fb he₀ he₁ hlen hfr hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hin hout
        _ _ _ _ _ _
      obtain ⟨_, _, _, hw₁⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hw₁] at hE
      rw [hE.inv_fnPtr, ← hw₁]
      exact ⟨_, .refl,
        (SubtypeM.fnPtrOld (m := .regular) (Α := G) hγ hΓ_fb he₀ he₁ hlen hfr hC'cl hΓ' hδ hΓ₃ hιlen
            hιlive
          hCcl hsat hin hout).mono hΓ⟩
  case fnIfThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [Ty.WellFormedL.ifThenElse_iff] at hw hw'
      obtain ⟨τ₀, τ₁, rfl, h₀, h₁⟩ := hE.inv_ifThenElse
      obtain ⟨x₀, hx₀, hs₀⟩ := ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1 Γ₂ A₂ hΓ hA F G _ hcov h₀
      obtain ⟨x₁, hx₁, hs₁⟩ := ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2 Γ₂ A₂ hΓ hA F G _ hcov h₁
      exact ⟨_, .ifThenElse hx₀ hx₁, .ifThenElse rfl rfl hs₀ hs₁⟩
  case fnCovariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      intro _ Γ₂ hΓ F G b' hE
      exact ih hw hw' hc hc' Γ₂ ∅ hΓ (by simp) F G b' LftCovers.empty hE
  case fnContravariant =>
      intros; intros
      intro hq
      exact absurd rfl hq
  case fnInvariant =>
      intros; intros; rename_i ih _ hw hw' hc hc'
      intro _ Γ₂ hΓ F G b' hE
      exact ih hw hw' hc hc' Γ₂ ∅ hΓ (by simp) F G b' LftCovers.empty hE

/-- Sanitizing commutes with erasure, for a value closed outside its layout
    annotations. -/
theorem SnapErasure.sanitize {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet}
    {y y' : Ty} (h : SnapErasure D Γ F y y') :
    y.LCv [] → SnapErasure D Γ F (y.sanitize []) (y'.sanitize []) := by
  induction h with
  | refl => exact fun _ => .refl
  | tuple hlen _ ih =>
      intro hl
      simp only [Ty.LCv, Tys.LCv_iff] at hl
      simp only [Ty.sanitize]
      refine .tuple (by simpa using hlen) fun i hi => ?_
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (hl _ (List.getElem_mem _))
  | mutBorrow _ ih =>
      intro hl
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .mutBorrow (ih hl.2.2)
  | mutLoan _ ih =>
      intro hl
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .mutLoan (ih hl.2)
  | shrLoanKeep _ ih =>
      intro hl
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .shrLoanKeep (ih hl.2)
  | shrLoanDrop hs _ ih =>
      intro hl
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .shrLoanDrop hs (ih hl.2)
  | resBorrow _ ih =>
      intro hl
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .resBorrow (ih hl.2.1)
  | resLoan _ _ ihc ihf =>
      intro hl
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .resLoan (ihc hl.2.2.1) (ihf hl.2.2.2.2)
  | box _ ih =>
      intro hl
      simp only [Ty.sanitize]
      exact .box (ih hl)
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro hl
      simp only [Ty.sanitize, LftVar.map_sanitize_ofOpt]
      have hfs := TypeDecl.sanitize_fieldTypes hD hd 0 αs τs
      refine .unfold hd hone hex (by simpa using hlenα) (by rw [← hfs]; simpa using hlen)
        fun k hk => ?_
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by
        rw [← hfs] at hk
        simpa using hk
      have hx : (T_d.fieldTypes 0 αs (τs.map (Ty.sanitize [])))[k]
          = ((T_d.fieldTypes 0 αs τs)[k]).sanitize [] := by
        simp only [← hfs, List.getElem_map]
      rw [hx, List.getElem_map]
      exact ih k hk' (TypeDecl.fieldTypes_LCv hD hd hl.2 k hk')
  | cons hlen _ ih =>
      intro hl
      have hυ := Tys.LCv_iff.mp hl
      simp only [Ty.sanitize]
      refine .cons (by simpa using hlen) fun k hk => ?_
      simp only [List.getElem_map]
      exact ih k (by simpa using hk) (hυ _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hl
      simp only [Ty.sanitize]
      exact .ifThenElse (ih₀ hl.1) (ih₁ hl.2)
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro hl
      simp only [Ty.LCv, Variants.LCv_iff] at hl
      rw [Ty.sanitize_variants, Ty.sanitize_variants]
      refine .variants (by simpa using hV) (fun n => ?_) (fun n υs υs' h h' => ?_)
        (fun n υs υs' h h' k hk hk' => ?_)
      · simp only [Variants.lookup_map_optMap_eq_none]
        exact hnone n
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        simpa using hlen n υs₀ υs₀' h₀ h₀'
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        rw [List.length_map] at hk hk'
        simp only [List.getElem_map]
        exact ih n υs₀ υs₀' h₀ h₀' k hk hk' (hl υs₀ (Variants.lookup_mem h₀) _
            (List.getElem_mem hk))


/-- An erasure of the sanitization of a value closed outside its layout
    annotations is the sanitization of an erasure of the value. -/
theorem SnapErasure.desanitize {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet}
    {s e : Ty} (h : SnapErasure D Γ F s e) :
    ∀ {x : Ty}, x.LCv [] → x.sanitize [] = s →
      ∃ x', SnapErasure D Γ F x x' ∧ x'.sanitize [] = e := by
  induction h with
  | refl => exact fun {x} _ hs => ⟨x, .refl, hs⟩
  | @tuple F es es' hlen _ ih =>
      intro x hl hs
      cases x with
      | tuple xs =>
          simp only [Ty.sanitize, Ty.tuple.injEq] at hs
          subst hs
          simp only [Ty.LCv, Tys.LCv_iff] at hl
          simp only [List.length_map] at hlen
          obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := xs.length)
            (P := fun i y => ∀ hi : i < xs.length, SnapErasure D Γ F xs[i] y ∧
              y.sanitize [] = es'[i]'(by omega))
            (fun i hi => by
              obtain ⟨y, hy, hye⟩ := ih i (by simpa using hi) (hl _ (List.getElem_mem hi))
                (by simp only [List.getElem_map])
              exact ⟨y, fun _ => ⟨hy, hye⟩⟩)
          refine ⟨.tuple ys, .tuple hys.symm fun i hi => (hP i (by omega) hi).1, ?_⟩
          simp only [Ty.sanitize, Ty.tuple.injEq]
          refine List.ext_getElem (by simp only [List.length_map]; omega) fun i h₁ _ => ?_
          simp only [List.getElem_map]
          exact (hP i (by simpa using h₁) (by simp only [List.length_map] at h₁; omega)).2
      | lit | var | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @mutBorrow F α p c c' _ ih =>
      intro x hl hs
      cases x with
      | mutBorrow a p₀ c₀ =>
          simp only [Ty.sanitize, Ty.mutBorrow.injEq] at hs
          obtain ⟨ha, hp, hc⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨c₁, hc₁, hce⟩ := ih hl.2.2 hc
          refine ⟨.mutBorrow α p₀ c₁, .mutBorrow hc₁, ?_⟩
          simp only [Ty.sanitize, LftVar.sanitize_bind_free, hp, hce]
      | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @mutLoan F α τ τ' _ ih =>
      intro x hl hs
      cases x with
      | mutLoan a t =>
          simp only [Ty.sanitize, Ty.mutLoan.injEq] at hs
          obtain ⟨ha, ht⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨t₁, ht₁, hte⟩ := ih hl.2 ht
          refine ⟨.mutLoan α t₁, .mutLoan ht₁, ?_⟩
          simp only [Ty.sanitize, LftVar.sanitize_bind_free, hte]
      | lit | var | tuple | mutBorrow | shrBorrow | shrLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @shrLoanKeep F δ τ τ' _ ih =>
      intro x hl hs
      cases x with
      | shrLoan a t =>
          simp only [Ty.sanitize, Ty.shrLoan.injEq] at hs
          obtain ⟨ha, ht⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨t₁, ht₁, hte⟩ := ih hl.2 ht
          refine ⟨.shrLoan δ t₁, .shrLoanKeep ht₁, ?_⟩
          simp only [Ty.sanitize, LftVar.sanitize_bind_free, hte]
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @shrLoanDrop F δ τ τ' hsub _ ih =>
      intro x hl hs
      cases x with
      | shrLoan a t =>
          simp only [Ty.sanitize, Ty.shrLoan.injEq] at hs
          obtain ⟨ha, ht⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨t₁, ht₁, hte⟩ := ih hl.2 ht
          exact ⟨t₁, .shrLoanDrop hsub ht₁, hte⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @resBorrow F α β p p' f _ ih =>
      intro x hl hs
      cases x with
      | resBorrow a p₀ b f₀ =>
          simp only [Ty.sanitize, Ty.resBorrow.injEq] at hs
          obtain ⟨ha, hp, hb, hf⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          rw [LftVar.sanitize_of_LC hl.2.2.1] at hb
          subst ha hb
          obtain ⟨p₁, hp₁, hpe⟩ := ih hl.2.1 hp
          refine ⟨.resBorrow α p₁ β f₀, .resBorrow hp₁, ?_⟩
          simp only [Ty.sanitize, LftVar.sanitize_bind_free, hpe, hf]
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @resLoan F α β p c c' f f' _ _ ihc ihf =>
      intro x hl hs
      cases x with
      | resLoan a p₀ c₀ b f₀ =>
          simp only [Ty.sanitize, Ty.resLoan.injEq] at hs
          obtain ⟨ha, hp, hc, hb, hf⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          rw [LftVar.sanitize_of_LC hl.2.2.2.1] at hb
          subst ha hb
          obtain ⟨c₁, hc₁, hce⟩ := ihc hl.2.2.1 hc
          obtain ⟨f₁, hf₁, hfe⟩ := ihf hl.2.2.2.2 hf
          refine ⟨.resLoan α p₀ c₁ β f₁, .resLoan hc₁ hf₁, ?_⟩
          simp only [Ty.sanitize, LftVar.sanitize_bind_free, hp, hce, hfe]
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @box F τ τ' _ ih =>
      intro x hl hs
      cases x with
      | box t =>
          simp only [Ty.sanitize, Ty.box.injEq] at hs
          obtain ⟨t₁, ht₁, hte⟩ := ih (x := t) hl hs
          exact ⟨.box t₁, .box ht₁, by simp only [Ty.sanitize, hte]⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | adt | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro x hl hs
      cases x with
      | adt T₀ as ts =>
          simp only [Ty.sanitize, Ty.adt.injEq] at hs
          obtain ⟨rfl, has, hts⟩ := hs
          have has' : as = αs.map LftVar.ofOpt := by
            rw [← has]
            exact ((List.map_congr_left (g := id)
              fun α hα => LftVar.sanitize_of_LC (hl.1 α hα)).trans (List.map_id _)).symm
          subst has'
          have hfs := TypeDecl.sanitize_fieldTypes hD hd 0 αs ts
          rw [hts] at hfs
          have hlf : (T_d.fieldTypes 0 αs ts).length = (T_d.fieldTypes 0 αs τs).length := by
            rw [← hfs, List.length_map]
          obtain ⟨us, hus, hP⟩ := SnapErasure.exists_list
            (n := (T_d.fieldTypes 0 αs ts).length)
            (P := fun k u => ∀ hk : k < (T_d.fieldTypes 0 αs ts).length,
              SnapErasure D Γ F (T_d.fieldTypes 0 αs ts)[k] u ∧
                u.sanitize [] = υs[k]'(by omega))
            (fun k hk => by
              obtain ⟨u, hu, hue⟩ := ih k (by omega)
                (TypeDecl.fieldTypes_LCv hD hd hl.2 k hk)
                (by simp only [← hfs, List.getElem_map])
              exact ⟨u, fun _ => ⟨hu, hue⟩⟩)
          refine ⟨.cons T₀ 0 ts us, .unfold hd hone hex hlenα
            (by omega) fun k hk => (hP k (by omega) hk).1, ?_⟩
          simp only [Ty.sanitize, Ty.cons.injEq, true_and]
          refine ⟨hts, List.ext_getElem (by simp only [List.length_map]; omega)
            fun k h₁ _ => ?_⟩
          simp only [List.getElem_map]
          exact (hP k (by simp only [List.length_map] at h₁; omega) (by simp only [List.length_map] at h₁; omega)).2
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | cons | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @cons F T n τs υs υs' hlen _ ih =>
      intro x hl hs
      cases x with
      | cons T₀ n₀ ts us =>
          simp only [Ty.sanitize, Ty.cons.injEq] at hs
          obtain ⟨rfl, rfl, hts, hus⟩ := hs
          subst hus
          have hυ := Tys.LCv_iff.mp hl
          simp only [List.length_map] at hlen
          obtain ⟨vs, hvs, hP⟩ := SnapErasure.exists_list (n := us.length)
            (P := fun k v => ∀ hk : k < us.length, SnapErasure D Γ F us[k] v ∧
              v.sanitize [] = υs'[k]'(by omega))
            (fun k hk => by
              obtain ⟨v, hv, hve⟩ := ih k (by simpa using hk) (hυ _ (List.getElem_mem hk))
                (by simp only [List.getElem_map])
              exact ⟨v, fun _ => ⟨hv, hve⟩⟩)
          refine ⟨.cons T₀ n₀ ts vs, .cons hvs.symm fun k hk => (hP k (by omega) hk).1, ?_⟩
          simp only [Ty.sanitize, Ty.cons.injEq, true_and]
          refine ⟨hts, List.ext_getElem (by simp only [List.length_map]; omega)
            fun k h₁ _ => ?_⟩
          simp only [List.getElem_map]
          exact (hP k (by simpa using h₁) (by simp only [List.length_map] at h₁; omega)).2
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | bot | fnPtr | symbolic | ifThenElse | variants => simp [Ty.sanitize] at hs
  | @ifThenElse F s τ₀ τ₁ τ₀' τ₁' _ _ ih₀ ih₁ =>
      intro x hl hs
      cases x with
      | ifThenElse s₀ t₀ t₁ =>
          simp only [Ty.sanitize, Ty.ifThenElse.injEq] at hs
          obtain ⟨rfl, h₀, h₁⟩ := hs
          obtain ⟨u₀, hu₀, he₀⟩ := ih₀ hl.1 h₀
          obtain ⟨u₁, hu₁, he₁⟩ := ih₁ hl.2 h₁
          exact ⟨.ifThenElse s₀ u₀ u₁, .ifThenElse hu₀ hu₁,
            by simp only [Ty.sanitize, he₀, he₁]⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | cons | bot | fnPtr | symbolic | variants => simp [Ty.sanitize] at hs
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro x hl hs
      cases x with
      | variants T₀ τs₀ V₀ =>
          rw [Ty.sanitize_variants] at hs
          injection hs with hT hτ hV₀
          subst hT hτ hV₀
          simp only [Ty.LCv, Variants.LCv_iff] at hl
          have hget : ∀ n υs₀, Variants.lookup V₀ n = some υs₀ →
              ∃ υs', Variants.lookup V' n = some υs' ∧
                Variants.lookup (V₀.map (Option.map (List.map (Ty.sanitize [])))) n =
                  some (υs₀.map (Ty.sanitize [])) := by
            intro n υs₀ h₀
            have h₁ : Variants.lookup (V₀.map (Option.map (List.map (Ty.sanitize [])))) n =
                some (υs₀.map (Ty.sanitize [])) := by
              rw [Variants.lookup_map_optMap, h₀]
              rfl
            obtain ⟨υs', h'⟩ := Option.ne_none_iff_exists'.mp
              (show Variants.lookup V' n ≠ none from fun e => by simp [(hnone n).mpr e] at h₁)
            exact ⟨υs', h', h₁⟩
          obtain ⟨W, hW, hnoneW, hPW⟩ := exists_variants (V := V₀)
            (P := fun n k y => ∀ υs₀ υs', Variants.lookup V₀ n = some υs₀ →
              Variants.lookup V' n = some υs' → ∀ (hk : k < υs₀.length) (hk' : k < υs'.length),
                SnapErasure D Γ F υs₀[k] y ∧ y.sanitize [] = υs'[k])
            (fun n υs₀ h₀ k hk => by
              obtain ⟨υs', h', h₁⟩ := hget n υs₀ h₀
              have hl' := hlen n _ υs' h₁ h'
              rw [List.length_map] at hl'
              obtain ⟨y, hy, hys⟩ := ih n _ υs' h₁ h' k (by simpa using hk) (by omega)
                (hl υs₀ (Variants.lookup_mem h₀) _ (List.getElem_mem hk))
                (by simp only [List.getElem_map])
              refine ⟨y, fun υs₁ υs₁' h₁' h₁'' _ _ => ?_⟩
              obtain rfl := Option.some.inj (h₀.symm.trans h₁')
              obtain rfl := Option.some.inj (h'.symm.trans h₁'')
              exact ⟨hy, hys⟩)
          refine ⟨.variants T₀ τs₀ W, .variants hW.symm hnoneW
            (fun n υs₀ ws h₀ hw => (hPW n υs₀ ws h₀ hw).1.symm)
            (fun n υs₀ ws h₀ hw k hk hkw => ?_), ?_⟩
          · obtain ⟨υs', h', h₁⟩ := hget n υs₀ h₀
            have := hlen n _ υs' h₁ h'
            rw [List.length_map] at this
            exact ((hPW n υs₀ ws h₀ hw).2 k hkw υs₀ υs' h₀ h' hk (by omega)).1
          · rw [Ty.sanitize_variants]
            congr 1
            refine Variants.ext_lookup (by simp [hW, ← hV]) fun n => ?_
            rw [Variants.lookup_map_optMap]
            cases hw : Variants.lookup W n with
            | none =>
                have h₀ := (hnoneW n).mpr hw
                have h₁ : Variants.lookup (V₀.map (Option.map (List.map (Ty.sanitize [])))) n =
                    none := by
                  rw [Variants.lookup_map_optMap, h₀]
                  rfl
                exact ((hnone n).mp h₁).symm
            | some ws =>
                obtain ⟨υs₀, h₀⟩ := Option.ne_none_iff_exists'.mp
                  (show Variants.lookup V₀ n ≠ none from fun e => by simp [(hnoneW n).mp e] at hw)
                obtain ⟨υs', h', h₁⟩ := hget n υs₀ h₀
                rw [h']
                have hl₀ := (hPW n υs₀ ws h₀ hw).1
                have hl' := hlen n _ υs' h₁ h'
                rw [List.length_map] at hl'
                simp only [Option.map_some, Option.some.injEq]
                refine List.ext_getElem (by simp; omega) fun k hk hk' => ?_
                simp only [List.getElem_map]
                exact ((hPW n υs₀ ws h₀ hw).2 k (by simpa using hk) υs₀ υs' h₀ h' (by
                  simp at hk; omega) hk').2
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box
      | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [Ty.sanitize] at hs

theorem Subtype.erasure_pullback {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {A : LftSet} {x y : Ty} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormed D Δ) {F G : LftSet} {y' : Ty}
    (hc : LftCovers Γ A F G) (hE : SnapErasure D Γ F y y') :
    ∃ x', SnapErasure D Γ F x x' ∧ Subtype D Δ Γ G x' y' := by
  have hl₀ : x.Closed := hw.closed
  have hw₁ := h.wf_fwd hD hw
  have hl₁ : y.Closed := hw₁.closed
  have hly' : y'.Closed := hE.lc hD hl₁
  obtain ⟨e, he, hse⟩ := Subtype.erasure_pullbackSanitized hD h hw.toL hw₁.toL hl₀ hl₁
    Γ A (Ctx.Le.refl Γ) (fun β hβ => Or.inl hβ) F G _ hc
    (hE.sanitize hD hl₁.toLCv)
  rw [Ty.sanitize_of_LC x [] hl₀] at he
  rw [Ty.sanitize_of_LC y' [] hly'] at hse
  exact ⟨e, he, hse⟩

/-! ### Validity of lifetimes -/

/-- Pointwise transport of `Tys.ValidLifetimes` between two lists of equal
    length. -/
theorem Tys.allValidLifetimes_of_getElem {Γ : LftCtx} {xs ys : List Ty}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), xs[i].ValidLifetimes Γ →
      (ys[i]'(by omega)).ValidLifetimes Γ)
    (hx : Tys.ValidLifetimes Γ xs) : Tys.ValidLifetimes Γ ys := by
  rw [Tys.allValidLifetimes_iff] at hx ⊢
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  exact h i (by omega) (hx _ (List.getElem_mem _))

/-- An erasure mentions no lifetime the erased value does not: it only drops
    shared loans and unfolds ADTs, whose instantiated field types are live
    whenever the ADT is. -/
theorem SnapErasure.allValidLifetimes {D : DeclCtx} {Γ : LftCtx}
    {F : LftSet} {x x' : Ty} (h : SnapErasure D Γ F x x') :
    ∀ Γ' : LftCtx, x.ValidLifetimes Γ' → x'.ValidLifetimes Γ' := by
  induction h with
  | refl => exact fun _ hv => hv
  | tuple hlen _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_tuple] at hv ⊢
      exact Tys.allValidLifetimes_of_getElem hlen (fun i hi => ih i hi Γ') hv
  | mutBorrow _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_mutBorrow] at hv ⊢
      exact ⟨hv.1, hv.2.1, ih Γ' hv.2.2⟩
  | mutLoan _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_mutLoan] at hv ⊢
      exact ⟨hv.1, ih Γ' hv.2⟩
  | shrLoanKeep _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_shrLoan] at hv ⊢
      exact ⟨hv.1, ih Γ' hv.2⟩
  | shrLoanDrop _ _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_shrLoan] at hv
      exact ih Γ' hv.2
  | resBorrow _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_resBorrow] at hv ⊢
      exact ⟨hv.1, hv.2.1, ih Γ' hv.2.2.1, hv.2.2.2⟩
  | resLoan _ _ ihc ihf =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_resLoan] at hv ⊢
      exact ⟨hv.1, hv.2.1, hv.2.2.1, ihc Γ' hv.2.2.2.1, ihf Γ' hv.2.2.2.2⟩
  | box _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_box] at hv ⊢
      exact ih Γ' hv
  | unfold hd _ _ _ hlen _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_adt] at hv
      rw [Ty.ValidLifetimes_cons]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) Γ'
        (TypeDecl.fieldTypes_allLive
          (fun α hα => LftValidV_ofOpt.mp (hv.1 _ (List.mem_map_of_mem hα))) hv.2 0
          (List.getElem_mem _))
  | cons hlen _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_cons] at hv ⊢
      exact Tys.allValidLifetimes_of_getElem hlen (fun i hi => ih i hi Γ') hv
  | ifThenElse _ _ ih₀ ih₁ =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_ifThenElse] at hv ⊢
      exact ⟨ih₀ Γ' hv.1, ih₁ Γ' hv.2⟩
  | @variants F T τs V V' hV hnone hlen _ ih =>
      intro Γ' hv
      rw [Ty.ValidLifetimes_variants] at hv ⊢
      intro υs' hυs' υ' hυ'
      obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
      obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp
        (fun e => by simp [(hnone n).mp e] at hn')
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ'
      have hl := hlen n υs υs' hn hn'
      exact ih n υs υs' hn hn' k (by omega) hk' Γ'
        (hv υs (Variants.lookup_mem hn) _ (List.getElem_mem _))

/-! ### The common form of L and GL, and its two readings -/

/-- **Guided erasure.** A subtyping at `A` factors, for any split of `A` between an
    erased index `F` and a residual index `G`, through an erasure of its source
    at `F` that lies below its target at `G`. This is `Subtype.erasure_pullback`
    read at the trivial erasure of the target. -/
theorem Subtype.guidedErasure {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {A F G : LftSet} {x y : Ty} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormed D Δ) (hc : LftCovers Γ A F G) :
    ∃ e, SnapErasure D Γ F x e ∧ Subtype D Δ Γ G e y :=
  h.erasure_pullback hD hw hc .refl

/-- The instance of `Subtype.guidedErasure` that erases the whole index. -/
theorem Subtype.guidedErasure_self {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {F : LftSet} {x y : Ty} (h : Subtype D Δ Γ F x y)
    (hw : x.WellFormed D Δ) :
    ∃ e, SnapErasure D Γ F x e ∧ Subtype D Δ Γ ∅ e y :=
  h.guidedErasure hD hw (fun a ha => Or.inl (SnapErasure.subsumed_self a ha))

/-- **Rollback view (L).** A subtyping at `F` factors through an erasure of its
    source at `F`, which is below the target at the empty index and a shared
    subtype of the source. -/
theorem Subtype.rollback_view {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {F : LftSet} {x y : Ty} (h : Subtype D Δ Γ F x y)
    (hw : x.WellFormed D Δ) :
    ∃ r, Subtype D Δ Γ F x r ∧ Subtype D Δ Γ ∅ r y ∧ SharedSubtype D Δ Γ r x := by
  obtain ⟨r, hr, hs⟩ := h.guidedErasure_self hD hw
  exact ⟨r, hr.sound hD hw, hs, hr.shared hD hw Γ⟩

/-- **Guided erasure (GL)**, in the form the reserved-loan transport consumes: a
    content relaxation `τ ≤_F σ` factors through an erasure `e` of `τ` with
    `e ≤_∅ σ`, and `e` mentions no lifetime `τ` does not. -/
theorem Subtype.guidedErase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {F : LftSet}
    {τ σ : Ty} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (h : Subtype D Δ Γ F τ σ) :
    ∃ e, Subtype D Δ Γ F τ e ∧ Subtype D Δ Γ ∅ e σ ∧
      ∀ Γ' : LftCtx, τ.ValidLifetimes Γ' → e.ValidLifetimes Γ' := by
  obtain ⟨e, he, hs⟩ := h.guidedErasure_self hD hw
  exact ⟨e, he.sound hD hw, hs, he.allValidLifetimes⟩

/-- **Erasure oracle.** One function erasing, at any index, any source towards any
    target: its result is always an erasure of the source, and lies below the
    target at `∅` whenever the source lies below it at the index. -/
theorem SnapErasure.exists_oracle {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx)
    (Γ : LftCtx) :
    ∃ E : LftSet → Ty → Ty → Ty,
      (∀ F x y, SnapErasure D Γ F x (E F x y)) ∧
      ∀ F x y, Subtype D Δ Γ F x y → x.WellFormed D Δ →
        Subtype D Δ Γ ∅ (E F x y) y := by
  classical
  have h : ∀ (F : LftSet) (x y : Ty), ∃ e, SnapErasure D Γ F x e ∧
      (Subtype D Δ Γ F x y → x.WellFormed D Δ → Subtype D Δ Γ ∅ e y) := by
    intro F x y
    by_cases hs : Subtype D Δ Γ F x y ∧ x.WellFormed D Δ
    · obtain ⟨e, he, hle⟩ := hs.1.guidedErasure_self hD hs.2
      exact ⟨e, he, fun _ _ => hle⟩
    · exact ⟨x, .refl, fun h₁ h₂ => (hs ⟨h₁, h₂⟩).elim⟩
  choose E hE using h
  exact ⟨E, fun F x y => (hE F x y).1, fun F x y => (hE F x y).2⟩

end BorrowCheck.BC

end
