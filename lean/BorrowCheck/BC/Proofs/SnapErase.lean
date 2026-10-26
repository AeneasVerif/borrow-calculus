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
inductive SnapErasure (D : DeclCtx) (Γ : LftCtx) : LftSet → Value → Value → Prop where
  | refl : ∀ {F : LftSet} {x : Value}, SnapErasure D Γ F x x
  | tuple : ∀ {F : LftSet} {xs xs' : List Value} (hlen : xs.length = xs'.length),
      (∀ i (hi : i < xs.length), SnapErasure D Γ F xs[i] xs'[i]) →
      SnapErasure D Γ F (.tuple xs) (.tuple xs')
  | mutBorrow : ∀ {F : LftSet} {α : Option Lifetime} {p c c' : Value},
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' →
      SnapErasure D Γ F (.mutBorrow α p c) (.mutBorrow α p c')
  | mutLoan : ∀ {F : LftSet} {α : Option Lifetime} {τ τ' : Value},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.mutLoan α τ) (.mutLoan α τ')
  | shrLoanKeep : ∀ {F : LftSet} {δ : Option Lifetime} {τ τ' : Value},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.shrLoan δ τ) (.shrLoan δ τ')
  | shrLoanDrop : ∀ {F : LftSet} {δ : Option Lifetime} {τ τ' : Value},
      LftSubsumed Γ F δ →
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.shrLoan δ τ) τ'
  | resBorrow : ∀ {F : LftSet} {α β : Option Lifetime} {p p' f : Value},
      SnapErasure D Γ (LftSet.filterLe Γ β F) p p' →
      SnapErasure D Γ F (.resBorrow α p β f) (.resBorrow α p' β f)
  | resLoan : ∀ {F : LftSet} {α β : Option Lifetime} {p c c' f f' : Value},
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' →
      SnapErasure D Γ F f f' →
      SnapErasure D Γ F (.resLoan α p c β f) (.resLoan α p c' β f')
  | box : ∀ {F : LftSet} {τ τ' : Value},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.box τ) (.box τ')
  | unfold : ∀ {F : LftSet} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs υs : List Value},
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      αs.length = T_d.lifetimes.length →
      (hlen : (T_d.fieldTypes 0 αs τs []).length = υs.length) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs []).length),
        SnapErasure D Γ F (T_d.fieldTypes 0 αs τs [])[k] υs[k]) →
      SnapErasure D Γ F (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs υs)
  | cons : ∀ {F : LftSet} {T : String} {n : Nat} {τs υs υs' : List Value}
      (hlen : υs.length = υs'.length),
      (∀ k (hk : k < υs.length), SnapErasure D Γ F υs[k] υs'[k]) →
      SnapErasure D Γ F (.cons T n τs υs) (.cons T n τs υs')
  | ifThenElse : ∀ {F : LftSet} {s : SymbolId} {τ₀ τ₁ τ₀' τ₁' : Value},
      SnapErasure D Γ F τ₀ τ₀' →
      SnapErasure D Γ F τ₁ τ₁' →
      SnapErasure D Γ F (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ₀' τ₁')

namespace SnapErasure

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **Soundness**: an erasure of a well-formed value is a subtyping at the erased index.
    The well-formedness gives the premises of the rebuilt rules on the unchanged
    annotations, and of Subtype-Adt-Struct at the unfolded ADTs. -/
theorem sound (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) :
    Subtype D Δ Γ F x x' := by
  revert hw
  induction h with
  | refl => exact fun _ => .refl rfl
  | tuple hlen _ ih =>
      intro hw
      have hws := Value.WellFormed.tuple_iff.mp hw
      exact .tuple rfl rfl hlen (fun i hi => ih i hi (hws _ (List.getElem_mem hi)))
  | mutBorrow _ ih =>
      intro hw
      have hr := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hr.2.2.1)
  | mutLoan _ ih =>
      intro hw
      exact .mutLoan rfl rfl (.refl rfl) (ih (Value.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoanKeep _ ih =>
      intro hw
      exact .shrLoan rfl rfl (.refl rfl)
        ((ih (Value.WellFormed.shrLoan_iff.mp hw).1).mono_alpha (Finset.subset_insert _ _))
  | shrLoanDrop hs _ ih =>
      intro hw
      obtain ⟨γ, hγ, hle⟩ := hs
      exact .shrLoanSubsumed rfl rfl (by decide) hγ hle (ih (Value.WellFormed.shrLoan_iff.mp hw).1)
  | resBorrow _ ih =>
      intro hw
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hr.2.1) (.refl rfl)
  | resLoan _ _ ihc ihf =>
      intro hw
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Value.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (ihc hwc) (ihf hwf)
  | box _ ih =>
      intro hw
      exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hw))
  | unfold hd hone hex hlenα hlen _ ih =>
      intro hw
      obtain ⟨⟨T_d', hd', -, -⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := []) hD hd hw
      exact .adtStruct rfl rfl hd hlenα hone hex rfl (fun _ _ => .refl rfl) rfl hlen
        (fun k hk => ih k hk (hfw k hk))
  | cons hlen _ ih =>
      intro hw
      have hr := Value.WellFormed.cons_iff.mp hw
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl)
        hlen (fun k hk => ih k hk (hr.2.2 _ (List.getElem_mem hk)))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw₀) (ih₁ hw₁)

/-- An erasure of a well-formed value is below it, at any context and index. The
    well-formedness gives the premises of Subtype-Cons-Adt at the folded ADTs (`unfold`). -/
theorem le (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) :
    ∀ (Γ' : LftCtx) (G : LftSet), Subtype D Δ Γ' G x' x := by
  revert hw
  induction h with
  | refl => exact fun _ _ _ => .refl rfl
  | tuple hlen _ ih =>
      intro hw
      have hws := Value.WellFormed.tuple_iff.mp hw
      exact fun Γ' G => .tuple rfl rfl hlen.symm
        (fun i hi => ih i (by omega) (hws _ (List.getElem_mem (by omega))) Γ' G)
  | mutBorrow _ ih =>
      intro hw
      have hwc := (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1
      exact fun Γ' G => .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hwc Γ' _)
  | mutLoan _ ih =>
      intro hw
      exact fun Γ' G => .mutLoan rfl rfl (.refl rfl) (ih (Value.WellFormed.mutLoan_iff.mp hw).1 Γ' G)
  | shrLoanKeep _ ih =>
      intro hw
      exact fun Γ' G => .shrLoan rfl rfl (.refl rfl)
        (ih (Value.WellFormed.shrLoan_iff.mp hw).1 Γ' _)
  | shrLoanDrop _ _ ih =>
      intro hw
      exact fun Γ' G => .shrLoanRight rfl rfl (ih (Value.WellFormed.shrLoan_iff.mp hw).1 Γ' _)
  | resBorrow _ ih =>
      intro hw
      have hwp := (Value.WellFormed.resBorrow_iff.mp hw).2.1
      exact fun Γ' G => .resBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hwp Γ' _) (.refl rfl)
  | resLoan _ _ ihc ihf =>
      intro hw
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Value.WellFormed.resLoan_iff.mp hw
      exact fun Γ' G =>
        .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (ihc hwc Γ' _) (ihf hwf Γ' G)
  | box _ ih =>
      intro hw
      exact fun Γ' G => .box rfl rfl (ih (Value.WellFormed.box_iff.mp hw) Γ' G)
  | unfold hd hone hex hlenα hlen _ ih =>
      intro hw
      obtain ⟨⟨T_d', hd', -, -⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := []) hD hd hw
      exact fun Γ' G => .consAdt rfl rfl hd hlenα rfl (fun _ _ => .refl rfl)
        (by omega) hex rfl hlen.symm (fun k hk => ih k (by omega) (hfw k (by omega)) Γ' G)
  | cons hlen _ ih =>
      intro hw
      have hws := (Value.WellFormed.cons_iff.mp hw).2.2
      exact fun Γ' G => .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen.symm
        (fun k hk => ih k (by omega) (hws _ (List.getElem_mem (by omega))) Γ' G)
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      exact fun Γ' G => .ifThenElse rfl rfl (ih₀ hw₀ Γ' G) (ih₁ hw₁ Γ' G)

/-- An erasure of a well-formed value is a shared subtype of it, at any context. -/
theorem shared (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hw : x.WellFormed D Δ) :
    ∀ Γ' : LftCtx, SharedSubtype D Δ Γ' x' x := by
  revert hw
  induction h with
  | refl => exact fun _ _ => .refl rfl
  | tuple hlen _ ih =>
      intro hw
      have hws := Value.WellFormed.tuple_iff.mp hw
      exact fun Γ' => .tuple rfl rfl hlen.symm
        (fun i hi => ih i (by omega) (hws _ (List.getElem_mem (by omega))) Γ')
  | mutBorrow _ ih =>
      intro hw
      have hwc := (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1
      exact fun Γ' => .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hwc Γ').of_empty_alpha
  | mutLoan _ ih =>
      intro hw
      exact fun Γ' => .mutLoan rfl rfl (.refl rfl) (ih (Value.WellFormed.mutLoan_iff.mp hw).1 Γ')
  | shrLoanKeep _ ih =>
      intro hw
      exact fun Γ' => SubtypeM.shrLoan_shared (ih (Value.WellFormed.shrLoan_iff.mp hw).1 Γ')
  | shrLoanDrop _ _ ih =>
      intro hw
      exact fun Γ' => .shrLoanRight rfl rfl (ih (Value.WellFormed.shrLoan_iff.mp hw).1
          Γ').of_empty_alpha
  | resBorrow _ ih =>
      intro hw
      have hwp := (Value.WellFormed.resBorrow_iff.mp hw).2.1
      exact fun Γ' => .resBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hwp Γ').of_empty_alpha
        (.refl rfl)
  | resLoan _ _ ihc ihf =>
      intro hw
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Value.WellFormed.resLoan_iff.mp hw
      exact fun Γ' =>
        .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (ihc hwc Γ').of_empty_alpha
          (ihf hwf Γ')
  | box _ ih =>
      intro hw
      exact fun Γ' => .box rfl rfl (ih (Value.WellFormed.box_iff.mp hw) Γ')
  | unfold hd hone hex hlenα hlen _ ih =>
      intro hw
      obtain ⟨⟨T_d', hd', -, -⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := []) hD hd hw
      exact fun Γ' => .consAdt rfl rfl hd hlenα rfl (fun _ _ => .refl rfl)
        (by omega) hex rfl hlen.symm (fun k hk => ih k (by omega) (hfw k (by omega)) Γ')
  | cons hlen _ ih =>
      intro hw
      have hws := (Value.WellFormed.cons_iff.mp hw).2.2
      exact fun Γ' => .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen.symm
        (fun k hk => ih k (by omega) (hws _ (List.getElem_mem (by omega))) Γ')
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      exact fun Γ' => .ifThenElse rfl rfl (ih₀ hw₀ Γ') (ih₁ hw₁ Γ')

/-- An erasure of a well-formed value is compatible with it. -/
theorem compat (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hx : x.WellFormed D Δ) : Compat D x x' :=
  (h.sound hD hx).toCompat hD hx

/-- An erasure keeps the shape. -/
theorem toShape {Γ : LftCtx} {F : LftSet} {x x' : Value} (h : SnapErasure D Γ F x x') :
    x.shape = x'.shape := by
  induction h with
  | refl => rfl
  | tuple hlen _ ih =>
      simp only [Value.shape]
      congr 1
      exact List.ext_getElem (by simpa using hlen) fun i hi _ => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi)
  | mutBorrow _ ih => simp only [Value.shape, ih]
  | mutLoan _ ih => simp only [Value.shape, ih]
  | shrLoanKeep _ ih => simp only [Value.shape, ih]
  | shrLoanDrop _ _ ih => simp only [Value.shape, ih]
  | resBorrow _ ih => simp only [Value.shape, ih]
  | resLoan _ _ ihc _ => simp only [Value.shape, ihc]
  | box _ ih => simp only [Value.shape, ih]
  | unfold => simp only [Value.shape]
  | cons => simp only [Value.shape]
  | ifThenElse _ _ ih₀ _ => simp only [Value.shape, ih₀]

private theorem fieldTypes_LC (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} (hd : D.HasTypeDecl T T_d)
    (hτ : Values.ClosedIn [] τs) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs []).length), (T_d.fieldTypes n αs τs [])[k].ClosedIn [] := by
  intro k hk
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) hmem k hk'
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.LC_substDecl _ [] _ τs hfield.closed
    (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hτ

/-- An erasure keeps a value locally closed. -/
theorem lc (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') : x.ClosedIn [] → x'.ClosedIn [] := by
  induction h with
  | refl => exact id
  | tuple hlen _ ih =>
      intro hx
      simp only [Value.ClosedIn, Values.LC_iff] at hx ⊢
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
      rw [Values.LC_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (fieldTypes_LC hD hd hx.2 k (by omega))
  | cons hlen _ ih =>
      intro hx
      refine ⟨hx.1, ?_⟩
      have hυ := Values.LC_iff.mp hx.2
      rw [Values.LC_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (hυ _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ => exact fun hx => ⟨ih₀ hx.1, ih₁ hx.2⟩

/-- An erasure keeps a value closed outside its layout annotations. -/
theorem lcv (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') : x.LCv [] → x'.LCv [] := by
  induction h with
  | refl => exact id
  | tuple hlen _ ih =>
      intro hx
      simp only [Value.LCv, Values.LCv_iff] at hx ⊢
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
      simp only [Value.LCv]
      rw [Values.LCv_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (TypeDecl.fieldTypes_LCv hD hd hx.2 k (by omega))
  | cons hlen _ ih =>
      intro hx
      have hυ := Values.LCv_iff.mp hx
      simp only [Value.LCv]
      rw [Values.LCv_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact ih k (by omega) (hυ _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ => exact fun hx => ⟨ih₀ hx.1, ih₁ hx.2⟩

/-- An erasure of a well-formed value is well formed. -/
theorem wellFormed (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hx : x.WellFormed D Δ) : x'.WellFormed D Δ :=
  (h.sound hD hx).wf_fwd hD hx

/-! ### Index helpers -/

/-- A finite family of existentials yields a list of witnesses. -/
theorem exists_list {n : Nat} {P : Nat → Value → Prop} (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List Value, ys.length = n ∧ ∀ i (hi : i < ys.length), P i ys[i] := by
  refine ⟨List.ofFn (fun i : Fin n => Classical.choose (h i i.2)), by simp, ?_⟩
  intro i hi
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i (by simpa using hi))

/-- Filtering below a longer lifetime preserves subsumption. -/
theorem filterLe_subsumed {Γ : LftCtx} {μ₁ μ₂ : Option Lifetime} {F₁ F₂ : LftSet}
    (hμ : LftLe Γ μ₁ μ₂) (h : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) :
    ∀ a ∈ LftSet.filterLe Γ μ₁ F₁, LftSubsumed Γ (LftSet.filterLe Γ μ₂ F₂) a := by
  intro a ha
  obtain ⟨hv, hle, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
  obtain ⟨c, hc, hbc⟩ := h b hb
  exact ⟨a, LftSet.mem_filterLe.mpr ⟨hv, .trans hle hμ, c, hc, .trans hab hbc⟩, .refl rfl⟩

theorem subsumed_self {Γ : LftCtx} {F : LftSet} : ∀ a ∈ F, LftSubsumed Γ F a :=
  fun a ha => ⟨a, ha, .refl rfl⟩

end SnapErasure

theorem LftCovers.filterLe {Γ : LftCtx} {A F G : LftSet} (μ : Option Lifetime)
    (h : LftCovers Γ A F G) :
    LftCovers Γ (LftSet.filterLe Γ μ A) (LftSet.filterLe Γ μ F)
      (LftSet.filterLe Γ μ G) := by
  intro a ha
  obtain ⟨hv, hle, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
  rcases h b hb with ⟨c, hc, hbc⟩ | ⟨c, hc, hbc⟩
  · exact Or.inl ⟨a, LftSet.mem_filterLe.mpr ⟨hv, hle, c, hc, .trans hab hbc⟩, .refl rfl⟩
  · exact Or.inr ⟨a, LftSet.mem_filterLe.mpr ⟨hv, hle, c, hc, .trans hab hbc⟩, .refl rfl⟩

theorem LftCovers.insert_keep {Γ : LftCtx} {A F G : LftSet} (β : Option Lifetime)
    (h : LftCovers Γ A F G) : LftCovers Γ (insert β A) F (insert β G) := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Or.inr ⟨a, Finset.mem_insert_self _ _, .refl rfl⟩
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
    (h : LftCovers Γ A F G) : LftCovers (Γ.kill α) A F G := by
  intro a ha
  rcases h a ha with ⟨c, hc, hac⟩ | ⟨c, hc, hac⟩
  · exact Or.inl ⟨c, hc, hac.kill_mono α⟩
  · exact Or.inr ⟨c, hc, hac.kill_mono α⟩

theorem LftLe.kill_live_inv {Γ : LftCtx} {α a b : Option Lifetime}
    (h : LftLe (Γ.kill α) a b) (hlive : LftLiveNonempty (Γ.kill α) a) : LftLe Γ a b := by
  rcases α with _ | α
  · exact h
  · exact h.killSet_live_inv hlive

theorem LftLiveNonempty.of_kill {Γ : LftCtx} {α a : Option Lifetime}
    (h : LftLiveNonempty (Γ.kill α) a) : LftLiveNonempty Γ a := by
  rcases a with _ | a
  · exact h.elim
  · rcases α with _ | α
    · exact h
    · exact (LftLive.kill_some_iff.mp h).1

/-- A lifetime live in `Γ` and not dead in `Γ'` is live in `Γ'`. -/
theorem LftLiveNonempty.of_not_dead_of_live {Γ Γ' : LftCtx} {a : Option Lifetime}
    (_hla : LftLiveNonempty Γ a) (hd : ¬ LftDead Γ' a) : LftLiveNonempty Γ' a := by
  by_contra hn
  exact hd (LftDead.of_not_liveNonempty hn)

/-- `LftLe.kill_live_inv` for a source that is not dead in the killed context. -/
theorem LftLe.kill_not_dead_inv {Γ : LftCtx} {α a b : Option Lifetime}
    (h : LftLe (Γ.kill α) a b) (hd : ¬ LftDead (Γ.kill α) a) : LftLe Γ a b := by
  rcases a with _ | a
  · exact (hd .empty).elim
  · exact h.kill_live_inv (by_contra fun hn => hd (.mem hn))

namespace SnapErasure

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ### Monotonicity in the erased index -/

/-- Erasing at `F₁` is erasing at any `F₂` subsuming `F₁`, with the same result. -/
theorem mono {Γ : LftCtx} {F₁ : LftSet} {x y : Value} (h : SnapErasure D Γ F₁ x y) :
    ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ F₂ a) → SnapErasure D Γ F₂ x y := by
  induction h with
  | refl => exact fun _ => .refl
  | tuple hlen _ ih => exact fun hF => .tuple hlen (fun i hi => ih i hi hF)
  | mutBorrow _ ih => exact fun hF => .mutBorrow (ih (filterLe_subsumed (.refl rfl) hF))
  | mutLoan _ ih => exact fun hF => .mutLoan (ih hF)
  | shrLoanKeep _ ih => exact fun hF => .shrLoanKeep (ih hF)
  | shrLoanDrop hs _ ih =>
      intro F₂ hF
      obtain ⟨γ, hγ, hle⟩ := hs
      obtain ⟨c, hc, hγc⟩ := hF γ hγ
      exact .shrLoanDrop ⟨c, hc, .trans hle hγc⟩ (ih hF)
  | resBorrow _ ih => exact fun hF => .resBorrow (ih (filterLe_subsumed (.refl rfl) hF))
  | resLoan _ _ ihc ihf =>
      exact fun hF => .resLoan (ihc (filterLe_subsumed (.refl rfl) hF)) (ihf hF)
  | box _ ih => exact fun hF => .box (ih hF)
  | unfold hd hone hex hlenα hlen _ ih =>
      exact fun hF => .unfold hd hone hex hlenα hlen (fun k hk => ih k hk hF)
  | cons hlen _ ih => exact fun hF => .cons hlen (fun k hk => ih k hk hF)
  | ifThenElse _ _ ih₀ ih₁ => exact fun hF => .ifThenElse (ih₀ hF) (ih₁ hF)

/-- Lifting an erasure below a shorter lifetime to a longer one. -/
theorem lift {Γ : LftCtx} {F : LftSet} {μ₁ μ₂ : Option Lifetime} {x y : Value}
    (hμ : LftLe Γ μ₁ μ₂) (h : SnapErasure D Γ (LftSet.filterLe Γ μ₁ F) x y) :
    SnapErasure D Γ (LftSet.filterLe Γ μ₂ F) x y :=
  h.mono (filterLe_subsumed hμ subsumed_self)

/-- Enlarging the erased index. -/
theorem union_left {Γ : LftCtx} {F G : LftSet} {x y : Value} (h : SnapErasure D Γ F x y) :
    SnapErasure D Γ (F ∪ G) x y :=
  h.mono fun a ha => ⟨a, Finset.mem_union_left _ ha, .refl rfl⟩

/-- Enlarging the erased index. -/
theorem union_right {Γ : LftCtx} {F G : LftSet} {x y : Value} (h : SnapErasure D Γ G x y) :
    SnapErasure D Γ (F ∪ G) x y :=
  h.mono fun a ha => ⟨a, Finset.mem_union_right _ ha, .refl rfl⟩

private theorem filterLe_union {Γ : LftCtx} {μ : Option Lifetime} {F G : LftSet} {x y : Value}
    (h : SnapErasure D Γ (LftSet.filterLe Γ μ F ∪ LftSet.filterLe Γ μ G) x y) :
    SnapErasure D Γ (LftSet.filterLe Γ μ (F ∪ G)) x y := by
  refine h.mono fun a ha => ⟨a, ?_, .refl rfl⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · exact LftSet.filterLe_mono Finset.subset_union_left ha
  · exact LftSet.filterLe_mono Finset.subset_union_right ha

/-! ### Inversion on the head of the erased value -/

theorem inv_lit {Γ : LftCtx} {F : LftSet} {t : Literal.Ty} {y : Value}
    (h : SnapErasure D Γ F (.lit t) y) : y = .lit t := by
  cases h with
  | refl => rfl

theorem inv_fnPtr {Γ : LftCtx} {F : LftSet} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ y : Value}
    (h : SnapErasure D Γ F (.fnPtr n C τs τ) y) : y = .fnPtr n C τs τ := by
  cases h with
  | refl => rfl

theorem inv_symbolic {Γ : LftCtx} {F : LftSet} {s : SymbolId} {t : Literal.Ty} {y : Value}
    (h : SnapErasure D Γ F (.symbolic s t) y) : y = .symbolic s t := by
  cases h with
  | refl => rfl

theorem inv_shrBorrow {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {τ y : Value}
    (h : SnapErasure D Γ F (.shrBorrow α τ) y) : y = .shrBorrow α τ := by
  generalize hx : (Value.shrBorrow α τ) = x at h
  cases h with
  | refl => rfl
  | _ => simp only [reduceCtorEq] at hx

theorem inv_bot {Γ : LftCtx} {F : LftSet} {τ y : Value}
    (h : SnapErasure D Γ F (.bot τ) y) : y = .bot τ := by
  cases h with
  | refl => rfl

theorem inv_mutBorrow {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {p c y : Value}
    (h : SnapErasure D Γ F (.mutBorrow α p c) y) :
    ∃ c', y = .mutBorrow α p c' ∧ SnapErasure D Γ (LftSet.filterLe Γ α F) c c' := by
  generalize hx : (Value.mutBorrow α p c) = x at h
  cases h with
  | refl => subst hx; exact ⟨c, rfl, .refl⟩
  | mutBorrow h =>
    injection hx
    subst_free
    exact ⟨_, rfl, h⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_mutLoan {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {τ y : Value}
    (h : SnapErasure D Γ F (.mutLoan α τ) y) :
    ∃ τ', y = .mutLoan α τ' ∧ SnapErasure D Γ F τ τ' := by
  generalize hx : (Value.mutLoan α τ) = x at h
  cases h with
  | refl => subst hx; exact ⟨τ, rfl, .refl⟩
  | mutLoan h =>
    injection hx
    subst_free
    exact ⟨_, rfl, h⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_box {Γ : LftCtx} {F : LftSet} {τ y : Value}
    (h : SnapErasure D Γ F (.box τ) y) : ∃ τ', y = .box τ' ∧ SnapErasure D Γ F τ τ' := by
  cases h with
  | refl => exact ⟨τ, rfl, .refl⟩
  | box h => exact ⟨_, rfl, h⟩

theorem inv_shrLoan {Γ : LftCtx} {F : LftSet} {δ : Option Lifetime} {τ y : Value}
    (h : SnapErasure D Γ F (.shrLoan δ τ) y) :
    (∃ τ', y = .shrLoan δ τ' ∧ SnapErasure D Γ F τ τ') ∨
      (LftSubsumed Γ F δ ∧ SnapErasure D Γ F τ y) := by
  generalize hx : (Value.shrLoan δ τ) = x at h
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

theorem inv_resBorrow {Γ : LftCtx} {F : LftSet} {α β : Option Lifetime} {p f y : Value}
    (h : SnapErasure D Γ F (.resBorrow α p β f) y) :
    ∃ p', y = .resBorrow α p' β f ∧ SnapErasure D Γ (LftSet.filterLe Γ β F) p p' := by
  generalize hx : (Value.resBorrow α p β f) = x at h
  cases h with
  | refl => subst hx; exact ⟨p, rfl, .refl⟩
  | resBorrow h =>
    injection hx
    subst_free
    exact ⟨_, rfl, h⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_resLoan {Γ : LftCtx} {F : LftSet} {α β : Option Lifetime} {p c f y : Value}
    (h : SnapErasure D Γ F (.resLoan α p c β f) y) :
    ∃ c' f', y = .resLoan α p c' β f' ∧
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' ∧ SnapErasure D Γ F f f' := by
  generalize hx : (Value.resLoan α p c β f) = x at h
  cases h with
  | refl => subst hx; exact ⟨c, f, rfl, .refl, .refl⟩
  | resLoan hc hf =>
    injection hx
    subst_free
    exact ⟨_, _, rfl, hc, hf⟩
  | _ => simp only [reduceCtorEq] at hx

theorem inv_ifThenElse {Γ : LftCtx} {F : LftSet} {s : SymbolId} {τ₀ τ₁ y : Value}
    (h : SnapErasure D Γ F (.ifThenElse s τ₀ τ₁) y) :
    ∃ τ₀' τ₁', y = .ifThenElse s τ₀' τ₁' ∧
      SnapErasure D Γ F τ₀ τ₀' ∧ SnapErasure D Γ F τ₁ τ₁' := by
  cases h with
  | refl => exact ⟨τ₀, τ₁, rfl, .refl, .refl⟩
  | ifThenElse h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

theorem inv_tuple {Γ : LftCtx} {F : LftSet} {xs : List Value} {y : Value}
    (h : SnapErasure D Γ F (.tuple xs) y) :
    ∃ xs', y = .tuple xs' ∧ ∃ hlen : xs.length = xs'.length,
      ∀ i (hi : i < xs.length), SnapErasure D Γ F xs[i] xs'[i] := by
  cases h with
  | refl => exact ⟨xs, rfl, rfl, fun _ _ => .refl⟩
  | tuple hlen h => exact ⟨_, rfl, hlen, h⟩

theorem inv_cons {Γ : LftCtx} {F : LftSet} {T : String} {n : Nat} {τs υs : List Value}
    {y : Value} (h : SnapErasure D Γ F (.cons T n τs υs) y) :
    ∃ υs', y = .cons T n τs υs' ∧ ∃ hlen : υs.length = υs'.length,
      ∀ k (hk : k < υs.length), SnapErasure D Γ F υs[k] υs'[k] := by
  cases h with
  | refl => exact ⟨υs, rfl, rfl, fun _ _ => .refl⟩
  | cons hlen h => exact ⟨_, rfl, hlen, h⟩

theorem inv_adt {Γ : LftCtx} {F : LftSet} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} {y : Value} (h : SnapErasure D Γ F (.adt T (αs.map LftVar.ofOpt) τs) y) :
    y = .adt T (αs.map LftVar.ofOpt) τs ∨
      ∃ T_d υs, D.HasTypeDecl T T_d ∧ T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] ∧
        αs.length = T_d.lifetimes.length ∧ y = .cons T 0 τs υs ∧
        ∃ hlen : (T_d.fieldTypes 0 αs τs []).length = υs.length,
          ∀ k (hk : k < (T_d.fieldTypes 0 αs τs []).length),
            SnapErasure D Γ F (T_d.fieldTypes 0 αs τs [])[k] υs[k] := by
  generalize hx : Value.adt T (αs.map LftVar.ofOpt) τs = x at h
  cases h with
  | refl => subst hx; exact Or.inl rfl
  | unfold hd hone hex hlenα hlen h =>
    injection hx
    subst_free
    exact Or.inr ⟨_, _, hd, hone, hex, hlenα, rfl, hlen, h⟩
  | _ => simp only [reduceCtorEq] at hx

/-- Two successive erasures compose into one erasure at the union index. -/
theorem trans {Γ : LftCtx} {F : LftSet} {x y : Value} (h₁ : SnapErasure D Γ F x y) :
    ∀ {G : LftSet} {z : Value}, SnapErasure D Γ G y z → SnapErasure D Γ (F ∪ G) x z := by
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

/-! ### Transfer across a change of lifetime context -/

/-- **Re-erasure.** An erasure in `Γ₁` is matched by an erasure in `Γ₂` that keeps
    every shared loan whose lifetime is dead in `Γ'`; at `Γ'` the latter is below
    the former, for a well-formed erased value. -/
theorem transfer (hD : D.WellFormed) {Γ₁ Γ₂ Γ' : LftCtx}
    (hle : ∀ {a b : Option Lifetime}, LftLe Γ₁ a b → ¬ LftDead Γ' a → LftLe Γ₂ a b)
    (hdead : ∀ {a b : Option Lifetime}, LftLe Γ₁ a b → LftDead Γ' b → LftDead Γ' a)
    (hlive : ∀ {a : Option Lifetime}, LftLiveNonempty Γ₁ a → ¬ LftDead Γ' a →
      LftLiveNonempty Γ₂ a)
    {F₁ : LftSet} {x y : Value} (h : SnapErasure D Γ₁ F₁ x y) (hw : x.WellFormed D Δ) :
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
          .trans (hle hab hda) hbc⟩, .refl rfl⟩
      · exact (hda (hdead hab hdb)).elim
  revert hw
  induction h with
  | refl => exact fun _ _ _ => ⟨_, .refl, fun _ => .refl rfl⟩
  | @tuple F xs xs' hlen _ ih =>
      intro hw F₂ hF
      have hws := Value.WellFormed.tuple_iff.mp hw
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
      have hr := Value.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨c, hc, hs⟩ := ih hr.2.2.1 (hfl hF)
      exact ⟨_, .mutBorrow hc, fun G => .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hs _)⟩
  | mutLoan _ ih =>
      intro hw F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih (Value.WellFormed.mutLoan_iff.mp hw).1 hF
      exact ⟨_, .mutLoan hτ, fun G => .mutLoan rfl rfl (.refl rfl) (hs G)⟩
  | shrLoanKeep _ ih =>
      intro hw F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih (Value.WellFormed.shrLoan_iff.mp hw).1 hF
      exact ⟨_, .shrLoanKeep hτ, fun G => .shrLoan rfl rfl (.refl rfl) (hs _)⟩
  | @shrLoanDrop F δ τ τ' hδ _ ih =>
      intro hw F₂ hF
      obtain ⟨τ₂, hτ, hs⟩ := ih (Value.WellFormed.shrLoan_iff.mp hw).1 hF
      by_cases hd : LftDead Γ' δ
      · exact ⟨_, .shrLoanKeep hτ, fun G => .shrLoanDeadLeft rfl rfl (by decide) hd (hs G)⟩
      · obtain ⟨γ, hγ, hδγ⟩ := hδ
        rcases hF γ hγ with ⟨c, hc, hγc⟩ | hdγ
        · exact ⟨τ₂, .shrLoanDrop ⟨c, hc, .trans (hle hδγ hd) hγc⟩ hτ, hs⟩
        · exact (hd (hdead hδγ hdγ)).elim
  | resBorrow _ ih =>
      intro hw F₂ hF
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      obtain ⟨p, hp, hs⟩ := ih hr.2.1 (hfl hF)
      exact ⟨_, .resBorrow hp,
        fun G => .resBorrow rfl rfl (.refl rfl) (.refl rfl) (hs _) (.refl rfl)⟩
  | resLoan _ _ ihc ihf =>
      intro hw F₂ hF
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨c, hc, hsc⟩ := ihc hwc (hfl hF)
      obtain ⟨f, hf, hsf⟩ := ihf hwf hF
      exact ⟨_, .resLoan hc hf,
        fun G => .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (hsc _) (hsf G)⟩
  | box _ ih =>
      intro hw F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih (Value.WellFormed.box_iff.mp hw) hF
      exact ⟨_, .box hτ, fun G => .box rfl rfl (hs G)⟩
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro hw F₂ hF
      have hargs := (Value.WellFormed.adt_iff.mp hw).2.1
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) (γs := []) hD hd hw
      obtain ⟨ys, hys, hP⟩ := exists_list (n := (T_d.fieldTypes 0 αs τs []).length)
        (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs []).length,
          SnapErasure D Γ₂ F₂ (T_d.fieldTypes 0 αs τs [])[k] y ∧
          ∀ G, Subtype D Δ Γ' G y (υs[k]'(by omega)))
        (fun k hk => by
          obtain ⟨y, hy, hs⟩ := ih k hk (hfw k hk) hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.cons T 0 τs ys,
        .unfold hd hone hex hlenα hys.symm (fun k hk => (hP k (by omega) hk).1),
        fun G => .cons rfl rfl rfl (fun _ _ => .refl rfl) (by omega)
          (fun k hk => (hP k hk (by omega)).2 G)⟩
  | @cons F T n τs υs υs' hlen _ ih =>
      intro hw F₂ hF
      have hr := Value.WellFormed.cons_iff.mp hw
      obtain ⟨ys, hys, hP⟩ := exists_list (n := υs.length)
        (P := fun k y => ∀ hk : k < υs.length, SnapErasure D Γ₂ F₂ υs[k] y ∧
          ∀ G, Subtype D Δ Γ' G y (υs'[k]'(by omega)))
        (fun k hk => by
          obtain ⟨y, hy, hs⟩ := ih k hk (hr.2.2 _ (List.getElem_mem hk)) hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hP k (by omega) hk).1),
        fun G => .cons rfl rfl rfl (fun _ _ => .refl rfl) (by omega)
          (fun k hk => (hP k hk (by omega)).2 G)⟩
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hw F₂ hF
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨τ₀, h₀, hs₀⟩ := ih₀ hw₀ hF
      obtain ⟨τ₁, h₁, hs₁⟩ := ih₁ hw₁ hF
      exact ⟨_, .ifThenElse h₀ h₁, fun G => .ifThenElse rfl rfl (hs₀ G) (hs₁ G)⟩

/-- Re-erasure into a killed context. -/
theorem transfer_kill (hD : D.WellFormed) {Γ : LftCtx} (α : Option Lifetime) {F : LftSet}
    {x y : Value} (h : SnapErasure D Γ F x y) (hw : x.WellFormed D Δ) :
    ∃ y', SnapErasure D (Γ.kill α) F x y' ∧ ∀ G, Subtype D Δ (Γ.kill α) G y' y :=
  h.transfer hD (fun hab _ => hab.kill_mono α) (fun hab hdb => hdb.leDead (hab.kill_mono α))
    (fun hla hd => LftLiveNonempty.of_not_dead_of_live hla hd) hw
    (fun a ha => Or.inl (subsumed_self a ha))

/-- Re-erasure out of a killed context. -/
theorem transfer_unkill (hD : D.WellFormed) {Γ : LftCtx} (α : Option Lifetime) {F : LftSet}
    {x y : Value} (h : SnapErasure D (Γ.kill α) F x y) (hw : x.WellFormed D Δ) :
    ∃ y', SnapErasure D Γ F x y' ∧ ∀ G, Subtype D Δ (Γ.kill α) G y' y :=
  h.transfer hD (fun hab hd => hab.kill_not_dead_inv hd)
    (fun hab hdb => hdb.leDead hab) (fun hla _ => hla.of_kill) hw
    (fun a ha => Or.inl (subsumed_self a ha))

end SnapErasure

/-! ### Forgettable values erase to forgettable values -/

/-- **FT.** A value forgettable at `A` erases, at `F`, to a value forgettable at the
    residual `G`, when `A` is covered by `F ∪ G`. -/
theorem Forgettable.snapErasure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {A : LftSet}
    {ins : Bool} {x : Value} (h : Forgettable D Δ Γ A ins x) {F G : LftSet}
    (hc : LftCovers Γ A F G) :
    ∃ x', SnapErasure D Γ F x x' ∧ Forgettable D Δ Γ G ins x' := by
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ A ins x _ => ∀ F G : LftSet, LftCovers Γ A F G →
      ∃ x', SnapErasure D Γ F x x' ∧ Forgettable D Δ Γ G ins x')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h F G hc
  case refl => intros; trivial
  case transRule => intros; trivial
  case literalValue => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case resBorrow => intros; trivial
  case resBorrowActivate => intros; trivial
  case resBorrowRight => intros; trivial
  case resLoan => intros; trivial
  case resLoanActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar =>
      intros; rename_i hv hcon F G _
      exact ⟨_, .refl, .var hv hcon⟩
  case fBox =>
      intros; rename_i hv hf _ F G _
      exact ⟨_, .refl, .box hv hf.change_alpha_inside⟩
  case fTuple =>
      intros; rename_i τs hv _ ih F G hc
      subst hv
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := τs.length)
        (P := fun i y => ∀ hi : i < τs.length, SnapErasure D _ F τs[i] y ∧
          Forgettable D Δ _ G _ y)
        (fun i hi => by
          obtain ⟨y, hy, hf⟩ := ih i hi F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      exact ⟨.tuple ys, .tuple hys.symm (fun i hi => (hP i (by omega) hi).1),
        .tuple rfl (fun i hi => (hP i hi (by omega)).2)⟩
  case fLit =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .lit hv⟩
  case fMutBorrow =>
      intros; rename_i hv hsub hinner _ _ F G _
      exact ⟨_, .refl, .mutBorrow hv hsub hinner.change_alpha_inside⟩
  case fShrBorrow =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .shrBorrow hv⟩
  case fMutLoan =>
      intros; rename_i hv _ hallow ih F G hc
      subst hv
      obtain ⟨τ', hτ, hf⟩ := ih F G hc
      exact ⟨_, .mutLoan hτ, .mutLoan rfl hf hallow⟩
  case fShrLoan =>
      intros; rename_i hv _ hallow ih F G hc
      subst hv
      /- A kept loan stays in the residual index; an erased one is covered by `F`. -/
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · obtain ⟨τ', hτ, hf⟩ := ih F _ (hc.insert_keep _)
        exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hf (Or.inl hins)⟩
      · obtain ⟨τ', hτ, hf⟩ := ih F _ (hc.insert_keep _)
        exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hf (Or.inr (Or.inl hdead))⟩
      · rcases hc γ hγ with ⟨c, hc', hγc⟩ | ⟨c, hc', hγc⟩
        · obtain ⟨τ', hτ, hf⟩ := ih F G (hc.insert_drop ⟨c, hc', .trans hle hγc⟩)
          exact ⟨τ', .shrLoanDrop ⟨c, hc', .trans hle hγc⟩ hτ, hf⟩
        · obtain ⟨τ', hτ, hf⟩ := ih F _ (hc.insert_keep _)
          exact ⟨_, .shrLoanKeep hτ,
            .shrLoan rfl hf (Or.inr (Or.inr ⟨c, hc', .trans hle hγc⟩))⟩
  case fResBorrow =>
      intros; rename_i hv _ ih F G hc
      subst hv
      obtain ⟨m, hm, hf⟩ := ih F G hc
      obtain ⟨p', rfl, hp⟩ := hm.inv_mutBorrow
      exact ⟨_, .resBorrow hp, .resBorrow rfl hf⟩
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf F G hc
      subst hv
      obtain ⟨m, hm, hfm⟩ := ihc F G hc
      obtain ⟨c', rfl, hc'⟩ := hm.inv_mutBorrow
      obtain ⟨l, hl, hfl⟩ := ihf F G hc
      obtain ⟨f', rfl, hf'⟩ := hl.inv_mutLoan
      exact ⟨_, .resLoan hc' hf', .resLoan rfl hfm hfl⟩
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft hfields _ F G _
      exact ⟨_, .refl, .adt hv hd hlenα hlenτ hlft hfields⟩
  case fCons =>
      intros; rename_i T T_d n τs υs hv hd hlenτ hn hlenυ _ ih F G hc
      subst hv
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k y => ∀ hk : k < υs.length, SnapErasure D _ F υs[k] y ∧
          Forgettable D Δ _ G _ y)
        (fun k hk => by
          obtain ⟨y, hy, hf⟩ := ih k hk F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl hd hlenτ hn (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fStruct =>
      intros; rename_i T T_d αs τs τf hv hd hlenα hlenτ hone hex hτf _ ih F G hc
      subst hv hτf
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs []).length)
        (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs []).length,
          SnapErasure D _ F (T_d.fieldTypes 0 αs τs [])[k] y ∧ Forgettable D Δ _ G _ y)
        (fun k hk => by
          obtain ⟨y, hy, hf⟩ := ih k hk F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      have hlf : (T_d.fieldTypes 0 αs τs []).length = (T_d.ctor 0).fields.length := by
        simp [TypeDecl.fieldTypes]
      exact ⟨.cons T 0 τs ys,
        .unfold hd hone hex hlenα.symm hys.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl hd hlenτ (by omega) (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fBot =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .bot hv⟩
  case fSymbolic =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .symbolic hv⟩
  case fnPtr => intros; trivial
  case fFnPtr =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .fnPtr hv⟩
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁ F G hc
      subst hv
      obtain ⟨τ₀, h₀, hf₀⟩ := ih₀ F G hc
      obtain ⟨τ₁, h₁, hf₁⟩ := ih₁ F G hc
      exact ⟨_, .ifThenElse h₀ h₁, .ifThenElse rfl hf₀ hf₁⟩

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
    {βs γs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d) (hυ : U_d.typeVars.length ≤ υs.length)
    {k : Nat} (hk : k < (U_d.fieldTypes n βs υs γs).length) :
    ((U_d.fieldTypes n βs υs γs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs =
      (U_d.fieldTypes n (βs.map (fun b => b.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))
        (γs.map (fun b => b.bind (T_d.lftArg αs))))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk) := by
  simp only [← TypeDecl.fieldTypes_substDecl (T_d := T_d) (αs := αs) (τs := τs) hD hd hυ,
    List.getElem_map]

/-- The type-variable case of `SnapErasure.pullback_substDecl`. -/
theorem SnapErasure.pullback_var {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t')
    {i : Nat} (hi : i < T_d.typeVars.length) (hle : .covariant ≤ (T_d.typeVars[i]).variance)
    (hf : (Value.var (T_d.typeVars[i]).name).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂
        ((Value.var (T_d.typeVars[i]).name).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
      Subtype D Δ Γ G e t' := by
  subst hf
  simp only [tyD] at hargs
  simp only [Value.substDecl] at E ⊢
  obtain ⟨a', ha, hs⟩ := hargs i hi hle F₁ G t' E
  exact ⟨a', ha.mono hF, hs⟩

/-- No declared type is a conditional. -/
private theorem WfVariance.not_ifThenElse {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {s : SymbolId} {a b : Value} :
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
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t') {a : String}
    (hv : WfDeclTy D .covariant T_d (.var a))
    (hf : (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' = t)
    {F₂ : LftSet} (hF : ∀ x ∈ F₁, LftSubsumed Γ F₂ x) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂ ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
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
    {Γ : LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOkC D T_d Δ τs τs')
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      SubtypeV D Δ Γ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (f.substDecl T_d (αs'.map LftVar.ofOpt) τs'))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t') :
    ∀ {f : Value}, f.substDecl T_d (αs'.map LftVar.ofOpt) τs' = t →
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
          simp only [Value.substDecl, Value.tuple.injEq] at hf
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
          simp only [Value.substDecl]
          refine ⟨.tuple es, .tuple (by simpa using hes.symm) (fun k hk => ?_),
            .tuple rfl rfl (by simp at hlen; omega) (fun k hk => ?_)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · exact (hP k (by omega) (by omega)).2
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @mutBorrow F₁ αt pt ct ct' hc ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.mutBorrow hc) hv hf hF G
      | mutBorrow α fp fc =>
          obtain ⟨i, hi, hα, hle, hgc⟩ := hv.mutBorrow_inv
          have hgp := hv.mutBorrow_inv_promise
          subst hα
          simp only [Value.substDecl, Value.mutBorrow.injEq] at hf
          obtain ⟨hαt, rfl, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          have hle' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          obtain ⟨e, he, hs⟩ := ih rfl hgc (SnapErasure.filterLe_subsumed hle' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutBorrow he,
            .mutBorrow rfl rfl hle' (hsub hgp).out_contra hs⟩
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @mutLoan F₁ αt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.mutLoan h) hv hf hF G
      | mutLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.mutLoan_inv
          subst hα
          simp only [Value.substDecl, Value.mutLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .mutLoan he, .mutLoan rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @shrLoanKeep F₁ δt τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.shrLoanKeep h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF (insert (T_d.lftArg αs' (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨_, .shrLoanKeep he, .shrLoan rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @shrLoanDrop F₁ δt τt τt' hδ h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.shrLoanDrop hδ h) hv hf hF G
      | shrLoan α f₀ =>
          obtain ⟨i, hi, hα, hle, hg⟩ := hv.shrLoanRegular_inv
          subst hα
          simp only [Value.substDecl, Value.shrLoan.injEq] at hf
          obtain ⟨hαt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain ⟨e, he, hs⟩ := ih rfl hg hF G
          obtain ⟨γ, hγ, hδγ⟩ := hδ
          obtain ⟨γ', hγ', hγγ'⟩ := hF γ hγ
          have hle' : LftLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name)
              (T_d.lftArg αs' (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, Option.bind_some]
          exact ⟨e, .shrLoanDrop ⟨γ', hγ', (hle'.trans hδγ).trans hγγ'⟩ he, hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @resBorrow F₁ αt βt pt pt' ft hp ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.resBorrow hp) hv hf hF G
      | resBorrow α fp β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hff⟩ := hv.resBorrow_invTF
          subst hα hβ
          simp only [Value.substDecl, Value.resBorrow.injEq] at hf
          obtain ⟨hαt, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hβ' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[j]).name)
              (T_d.lftArg αs (T_d.lifetimes[j]).name) := LftComp.of_le hβle (hlft j hj)
          obtain ⟨e, he, hs⟩ := ih rfl hfp (SnapErasure.filterLe_subsumed hβ' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[j]).name) G)
          simp only [Value.substDecl, substLftVar_name]
          exact ⟨_, .resBorrow he, .resBorrow rfl rfl (LftComp.of_le hαle (hlft i hi)) hβ' hs
            (hsub hff).out_contra⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @resLoan F₁ αt βt pt ct ct' ft ft' hc hf' ihc ihf =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.resLoan hc hf') hv hf hF G
      | resLoan α fp fc β ff =>
          obtain ⟨i, hi, j, hj, hα, hβ, hαle, hβle, hfp, hfc, hff⟩ := hv.resLoan_invTF
          subst hα hβ
          simp only [Value.substDecl, Value.resLoan.injEq] at hf
          obtain ⟨hαt, rfl, rfl, hβt, rfl⟩ := hf
          obtain rfl := substLftVar_name_eq hαt
          obtain rfl := substLftVar_name_eq hβt
          have hα' : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hαle (hlft i hi)
          obtain ⟨ec, hec, hsc⟩ := ihc rfl hfc (SnapErasure.filterLe_subsumed hα' hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          obtain ⟨ef, hef, hsf⟩ := ihf rfl hff hF G
          simp only [Value.substDecl, substLftVar_name]
          exact ⟨_, .resLoan hec hef, .resLoan rfl rfl hα' (LftComp.of_le hβle (hlft j hj))
            (hsub hfp).out_contra hsc hsf⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @box F₁ τt τt' h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.box h) hv hf hF G
      | box f₀ =>
          simp only [Value.substDecl, Value.box.injEq] at hf
          subst hf
          obtain ⟨e, he, hs⟩ := ih rfl hv.box_inv hF G
          simp only [Value.substDecl]
          exact ⟨_, .box he, .box rfl rfl hs⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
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
              simp only [Value.substDecl, Value.adt.injEq, TypeDecl.map_substLftVar_ofOpt] at hf
              obtain ⟨rfl, hβ, rfl⟩ := hf
              have hβ' := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hβ
              subst hβ'
              obtain rfl := hd.unique hd₀
              have hυ : U_d.typeVars.length ≤ υs₀.length := by omega
              have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
                  (U_d.fieldTypes 0 βs υs []).length = (U_d.ctor 0).fields.length := by
                simp [TypeDecl.fieldTypes]
              obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list
                (n := (U_d.fieldTypes 0 βs₀ υs₀ []).length)
                (P := fun k e => ∀ hk : k < (U_d.fieldTypes 0 βs₀ υs₀ []).length,
                  SnapErasure D Γ F₂
                    ((U_d.fieldTypes 0 βs₀ υs₀ [])[k].substDecl T_d (αs.map LftVar.ofOpt) τs) e ∧
                  Subtype D Δ Γ G e (ws[k]'(by rw [← hlen, hlf]; rw [hlf] at hk; exact hk)))
                (fun k hk => by
                  obtain ⟨e, he, hs⟩ := ih k (by rw [hlf]; rw [hlf] at hk; exact hk)
                    (TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk)
                    (WfDeclTy.fieldType hD hd hv hex hk) hF G
                  exact ⟨e, fun _ => ⟨he, hs⟩⟩)
              have hwα := Value.WellFormed.adt_iff.mp hv.wf
              simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
              refine ⟨.cons U₀ 0 (υs₀.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
                .unfold hd hone hex (by simp only [List.length_map]; exact hlenα₀.symm)
                  (by simp only [hes, hlf]) (fun k hk => ?_),
                .cons rfl rfl (by simp) (fun j hj => ?_)
                  (by simp only [hes, hlf, ← hlen])
                  (fun k hk => (hP k (by omega) (by omega)).2)⟩
              · have hk' : k < (U_d.fieldTypes 0 βs₀ υs₀ []).length := by
                  rw [hlf]; rw [hlf] at hk; exact hk
                have hgt := TypeDecl.fieldTypes_substDecl_getElem (γs := []) (T_d := T_d)
                  (αs := αs) (τs := τs) hD hd hυ hk'
                simp only [List.map_nil] at hgt
                rw [← hgt]
                exact (hP k (by omega) hk').1
              · simp only [List.length_map] at hj
                simp only [List.getElem_map]
                exact Value.compat_substDecl hok.toSubstWfOk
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
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @cons F₁ U n υt ws ws' hlen h ih =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.cons hlen h) hv hf hF G
      | cons U₀ n₀ us fs =>
          simp only [Value.substDecl, Value.cons.injEq] at hf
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
          simp only [Value.substDecl]
          refine ⟨.cons U₀ n₀ (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) es,
            .cons (by simpa using hes.symm) (fun k hk => ?_),
            .cons rfl rfl (by simp) (fun j hj => ?_) (by simp at hlen; omega)
              (fun k hk => (hP k (by omega) (by omega)).2)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Value.compat_substDecl hok.toSubstWfOk (hargsW _ (List.getElem_mem hj)).toBound
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ => simp [Value.substDecl] at hf
  | @ifThenElse F₁ s τ₀ τ₁ τ₀' τ₁' h₀ h₁ _ _ =>
      intro f hf hv F₂ hF G
      cases f with
      | var a => exact SnapErasure.pullback_var_wf hargs (.ifThenElse h₀ h₁) hv hf hF G
      | ifThenElse _ _ _ => exact absurd hv.variance WfVariance.not_ifThenElse
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ => simp [Value.substDecl] at hf

/-- Inversion of `Forgettable-MutableBorrow`. -/
private theorem Forgettable.mutBorrow_inv' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {β : Option Lifetime} {p c : Value}
    (h : Forgettable D Δ Γ Α inside (.mutBorrow β p c)) :
    Subtype D Δ (Γ.kill β) ∅ c p ∧ Forgettable D Δ Γ ∅ true c := by
  cases h with
  | mutBorrow he hs hf =>
    injection he
    subst_free
    exact ⟨hs, hf.change_alpha_inside⟩
  | var he | box he | tuple he | lit he | shrBorrow he | mutLoan he | shrLoan he
  | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
  | symbolic he | ifThenElse he => cases he

/-- Erasing a value closed outside its layout annotations keeps it
    forgettable: a dropped shared loan only removes an obligation, and the
    fields of an unfolded ADT are forgettable whenever the ADT is (this is where
    closedness is needed, for `TypeDecl.fieldTypes_forgettableLC`). -/
theorem SnapErasure.forgettable {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γe Γ : LftCtx} {F : LftSet} {x x' : Value} (h : SnapErasure D Γe F x x') :
    ∀ {A : LftSet} {ins : Bool}, x.WellFormedL D Δ → x.Closed →
      Forgettable D Δ Γ A ins x → Forgettable D Δ Γ A ins x' := by
  induction h with
  | refl => exact fun _ _ hf => hf
  | tuple hlen _ ih =>
      intro A ins hw hl hf
      have hw' := Value.WellFormedL.tuple_iff.mp hw
      cases hf with
      | tuple he hall =>
          cases he
          refine .tuple rfl fun i hi => ?_
          exact ih i (by omega) (hw' _ (List.getElem_mem _))
            (by lcv_close) (hall i (by omega))
      | var he | box he | lit he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | mutBorrow hce ih =>
      intro A ins hw hl hf
      obtain ⟨-, -, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨hs, hfc⟩ := hf.mutBorrow_inv'
      exact .mutBorrow rfl ((hce.le hD (hwc.toWF (by lcv_close)) _ _).trans hs)
        (ih hwc (by lcv_close) hfc).change_alpha_inside
  | mutLoan _ ih =>
      intro A ins hw hl hf
      cases hf with
      | mutLoan he hfτ hd =>
          injection he
          subst_free
          exact .mutLoan rfl (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hfτ) hd
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | shrLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | shrLoanKeep _ ih =>
      intro A ins hw hl hf
      cases hf with
      | shrLoan he hfτ hd =>
          injection he
          subst_free
          exact .shrLoan rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hfτ) hd
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | shrLoanDrop _ _ ih =>
      intro A ins hw hl hf
      cases hf with
      | shrLoan he hfτ hd =>
          injection he
          subst_free
          exact (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hfτ).change_alpha_insert
            hd (Finset.Subset.refl _)
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | resBorrow hpe ih =>
      intro A ins hw hl hf
      have hwp := (Value.WellFormedL.resBorrow_iff.mp hw).2.1
      cases hf with
      | resBorrow he hfm =>
          injection he
          subst_free
          obtain ⟨hs, hfp⟩ := hfm.mutBorrow_inv'
          exact .resBorrow rfl
            (.mutBorrow rfl ((hpe.le hD (hwp.toWF (by lcv_close)) _ _).trans hs)
              (ih hwp (by lcv_close) hfp).change_alpha_inside)
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | resLoan hce hfe ihc ihf =>
      intro A ins hw hl hf
      have hw' := Value.WellFormedL.resLoan_iff.mp hw
      cases hf with
      | resLoan he hfm hfl =>
          injection he
          subst_free
          obtain ⟨hs, hfc⟩ := hfm.mutBorrow_inv'
          refine .resLoan rfl
            (.mutBorrow rfl ((hce.le hD (hw'.2.2.2.1.toWF (by lcv_close)) _ _).trans hs)
              (ihc hw'.2.2.2.1 (by lcv_close) hfc).change_alpha_inside) ?_
          cases hfl with
          | mutLoan he' hfτ hd =>
              injection he'
              subst_free
              exact .mutLoan rfl (ihf hw'.2.2.2.2 (by lcv_close) hfτ) hd
          | var he' | box he' | tuple he' | lit he' | mutBorrow he' | shrBorrow he' | shrLoan he'
          | resBorrow he' | resLoan he' | adt he' | cons he' | struct he' | bot he' | fnPtr he'
          | symbolic he' | ifThenElse he' => cases he'
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resBorrow he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | box _ ih =>
      intro A ins hw hl hf
      cases hf with
      | box he hfτ =>
          cases he
          exact .box rfl (ih (Value.WellFormedL.box_iff.mp hw) (by lcv_close) hfτ)
      | var he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | adt he | cons he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro A ins hw hl hf
      have hwa := Value.WellFormedL.adt_iff.mp hw
      have hfields : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs []).length),
          Forgettable D Δ Γ A ins (T_d.fieldTypes 0 αs τs [])[k] := by
        cases hf with
        | adt he hd' hlenα' hlenτ' hlft hfg =>
            injection he
            subst_free
            obtain rfl := hd.unique hd'
            intro k hk
            exact (TypeDecl.fieldTypes_forgettableLC hD hd hlenτ'.symm hwa.2
              (Values.LC_iff.mp (by lcv_close)) hlft hfg
              0 hex (List.getElem_mem hk)).change_indices.of_empty_alpha
        | struct he hd' _ _ _ _ hτf hall =>
            injection he
            subst_free
            obtain rfl := hd.unique hd'
            exact hall
        | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
        | shrLoan he | resBorrow he | resLoan he | cons he | bot he | fnPtr he | symbolic he
        | ifThenElse he => cases he
      obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
      obtain rfl := hd.unique hd₁
      refine .cons rfl hd hlenτd (by omega) (by rw [← hlen]; simp [TypeDecl.fieldTypes])
        fun k hk => ?_
      exact ih k (by omega) (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega))
        (by lcv_close) (hfields k (by omega))
  | cons hlen _ ih =>
      intro A ins hw hl hf
      have hwc := (Value.WellFormedL.cons_iff.mp hw).2.2
      cases hf with
      | cons he hd hlenτ hn hlenυ hall =>
          cases he
          exact .cons rfl hd hlenτ hn (by omega) fun k hk =>
            ih k (by omega) (hwc _ (List.getElem_mem _)) (by lcv_close)
              (hall k (by omega))
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resBorrow he | resLoan he | adt he | struct he | bot he | fnPtr he
      | symbolic he | ifThenElse he => cases he
  | ifThenElse _ _ ih₀ ih₁ =>
      intro A ins hw hl hf
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      cases hf with
      | ifThenElse he h₀ h₁ =>
          cases he
          exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) h₀)
            (ih₁ hr.2.2 (by lcv_close) h₁)
      | var he | box he | tuple he | lit he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resBorrow he | resLoan he | adt he | cons he | struct he | bot he
      | fnPtr he | symbolic he => cases he

/-! ### The pullback -/

/-- The erasure pullback at a context and an index: an erasure of the target at
    `F` lifts to an erasure of the source at `F`, the two being related at `G`,
    whenever the index is covered by `F ∪ G`. Proof-only. -/
private abbrev PullAt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : LftSet)
    (x y : Value) : Prop :=
  ∀ (F G : LftSet) (y' : Value), LftCovers Γ A F G → SnapErasure D Γ F y y' →
    ∃ x', SnapErasure D Γ F x x' ∧ Subtype D Δ Γ G x' y'

/-- `PullAt` at every weaker context and at every index containing `A` up to
    lifetimes dead there: the monotone form `subtypeBlock_closedRec` needs.
    Proof-only. -/
private abbrev PullUp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (A : LftSet)
    (x y : Value) : Prop :=
  ∀ (Γ₂ : LftCtx) (A₂ : LftSet), Ctx.Le Γ Γ₂ → (∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a) →
    PullAt D Δ Γ₂ A₂ x y

/-- The variance-indexed form of `PullUp` (at the empty index). Proof-only. -/
private abbrev PullUpV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (x y : Value) : Prop :=
  p ≠ .contravariant → ∀ (Γ₂ : LftCtx), Ctx.Le Γ Γ₂ → ∀ (F G : LftSet) (b' : Value),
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
    ∀ a ∈ A, a ∈ A₂ ∨ LftDead (Γ₂.kill α) a :=
  fun a ha => (hA a ha).imp id (Ctx.Le.kill_self Γ₂ α).lftDead

private theorem pullUp_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ₂ : LftCtx} {A A₂ : LftSet}
    {ins : Bool} {v : Value} (hA : ∀ a ∈ A, a ∈ A₂ ∨ LftDead Γ₂ a)
    (h : Forgettable D Δ Γ₂ A ins v) : Forgettable D Δ Γ₂ A₂ ins v :=
  h.change_alpha fun β hβ => (hA β hβ).elim
    (fun h' => Or.inr (Or.inr ⟨β, h', .refl rfl⟩)) (fun hd => Or.inr (Or.inl hd))

private theorem SubtypeMV.monoSE {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {m : SubtypeMode} {p : Variance} {a b : Value} (h : SubtypeMV D Δ Γ m p a b)
    (hΓ : Ctx.Le Γ Γ') : SubtypeMV D Δ Γ' m p a b := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ)
  | contravariant h => exact .contravariant (h.mono hΓ)
  | invariant h h' => exact .invariant (h.mono hΓ) (h'.mono hΓ)

set_option maxHeartbeats 1000000 in
/-- The erasure pullback on derivations between locally closed values
    (`subtypeBlock_closedRecD`). Every rule is handled as in a plain induction,
    at a weaker context and a larger index; `Subtype-Trans` composes the two
    pullbacks. The closedness of the source is what keeps the erased source of
    `Subtype-MutLoan-Right` forgettable (`SnapErasure.forgettable`). The recursive
    well-formedness and the closedness of both endpoints give their full
    well-formedness, which the erasures of the source and the rebuilt rules ask. The
    `fnptr`-mode derivations (premises of Subtype-FnPtr and of `Callable` ADT arguments)
    are handled like the regular ones. -/
private theorem Subtype.erasure_pullbackSanitized {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {A : LftSet} {x y : Value} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormedL D Δ) (hw' : y.WellFormedL D Δ) (hc : x.Closed) (hc' : y.Closed) :
    PullUp D Δ Γ A (x.sanitize []) (y.sanitize []) := by
  refine (subtypeBlock_closedRecD (Δ := Δ) hD
      (fun _ _ _ => True) (fun _ _ _ _ => True)
      (fun Γ A v w => PullUp D Δ Γ A v w)
      (fun Γ p v w => PullUpV D Δ Γ p v w)
      (fun Γ A v w => PullUp D Δ Γ A v w)
      (fun Γ p v w => PullUpV D Δ Γ p v w)
      (fun _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ h₀ h₁ Γ₂ A₂ hΓ hA F G y' hcov hE => by
        obtain ⟨m', hm, hs₂⟩ := h₁ Γ₂ A₂ hΓ hA F G y' hcov hE
        obtain ⟨x', hx, hs₁⟩ := h₀ Γ₂ A₂ hΓ hA F G m' hcov hm
        exact ⟨x', hx, .transRule hs₁ hs₂⟩)
      (fun _ _ _ _ _ _ _ h₀ h₁ Γ₂ A₂ hΓ hA F G y' hcov hE => by
        obtain ⟨m', hm, hs₂⟩ := h₁ Γ₂ A₂ hΓ hA F G y' hcov hE
        obtain ⟨x', hx, hs₁⟩ := h₀ Γ₂ A₂ hΓ hA F G m' hcov hm
        exact ⟨x', hx, .transRule hs₁ hs₂⟩)
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanSame ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanSame ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse).2.1 h hw hw' hc hc'
  case sRefl | sLiteralValue | sMutBorrow | sShrBorrow | sMutLoan | sShrLoan
    | sResBorrow | sResBorrowActivate | sResBorrowRight | sSharedResLoan | sSharedResLoanActivate
    | sResLoanDeadRight | sBox | sTuple | sSharedBot | sMutLoanDeadLeft | sSharedShrLoanLeft
    | sSharedMutLoanRight | sMutLoanSame | sShrLoanRight | sAdt | sCons | sConsAdt | sAdtStruct | sFnPtr
    | sSymbolicElim | sSymbolicSubtype | sIfThenElse | sCovariant | sContravariant
    | sInvariant =>
      intros; intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse =>
      intros; intros; trivial
  case refl =>
      intros; intros; rename_i he₀ _ _ _ _
      subst he₀
      intro Γ₂ A₂ _ _ F G y' _ hE
      exact ⟨y', hE, .refl rfl⟩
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
      obtain ⟨l, hl, hs⟩ := ih (by simp) (by simp) (by simp [Value.ClosedIn])
        (by simp [Value.ClosedIn]) Γ₂ A₂ hΓ hA F G _ hcov .refl
      rw [hl.inv_lit] at hs
      exact ⟨_, .refl, .symbolicSubtype he₀ rfl (by decide) hs⟩
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      obtain ⟨τ₀, τ₁, rfl, h₀, h₁⟩ := hE.inv_ifThenElse
      obtain ⟨x₀, hx₀, hs₀⟩ := ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1 Γ₂ A₂ hΓ hA F G _ hcov h₀
      obtain ⟨x₁, hx₁, hs₁⟩ := ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2 Γ₂ A₂ hΓ hA F G _ hcov h₁
      exact ⟨_, .ifThenElse hx₀ hx₁, .ifThenElse rfl rfl hs₀ hs₁⟩
  case mutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp _ _ ihc hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨-, -, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨-, -, hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hw'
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
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (Value.WellFormedL.mutLoan_iff.mp hw') hc.2 hc'.2 Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .mutLoan hx, .mutLoan rfl rfl (hΓ.lftLe hle) hs⟩
  case shrLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ := Value.WellFormedL.shrLoan_iff.mp hw
      have hwτ' := Value.WellFormedL.shrLoan_iff.mp hw'
      have hle₂ := hΓ.lftLe hle
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨_, .shrLoanKeep hx, .shrLoan rfl rfl hle₂ hs⟩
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
      obtain ⟨px, hpx, hs⟩ := ihp (Value.WellFormedL.resBorrow_iff.mp hw).2.1
        (Value.WellFormedL.resBorrow_iff.mp hw').2.1 hc.2.1 hc'.2.1 Γ₂ _ hΓ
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
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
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
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      obtain ⟨f'', rfl, hf''⟩ := hE.inv_mutLoan
      exact ⟨_, .resLoan .refl hf'', .resLoanActivate rfl rfl (by decide) (hΓ.lftDead hd)
        (hcf.trans (hf''.compat hD (hr.2.2.2.2.toWF hc.2.2.2.2))) (hfg.mono hΓ)⟩
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf _ hw' _ hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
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
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.shrLoan_iff.mp hw) hw' hc.2 hc' Γ₂ A₂ hΓ hA F G
          y' hcov hE
      rcases hA _ hβ with hβ₂ | hd
      · rcases hcov _ hβ₂ with ⟨γ, hγ, hβγ⟩ | ⟨γ, hγ, hβγ⟩
        · exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle₂ hβγ⟩ hx, hs⟩
        · exact ⟨_, .shrLoanKeep hx, .shrLoanSubsumed rfl rfl (by decide) hγ (.trans hle₂ hβγ) hs⟩
      · exact ⟨_, .shrLoanKeep hx, .shrLoanDeadLeft rfl rfl (by decide) (hd.leDead hle₂) hs⟩
  case box =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_box
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.box_iff.mp hw)
        (Value.WellFormedL.box_iff.mp hw') hc hc' Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .box hx, .box rfl rfl hs⟩
  case tuple =>
      intros; intros; rename_i τs τs' he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_tuple
      have hwτ := Value.WellFormedL.tuple_iff.mp hw
      have hwτ' := Value.WellFormedL.tuple_iff.mp hw'
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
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
      intros; intros; rename_i he₀ he₁ hfg hcomp _ hw _ hc _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_bot]
      obtain ⟨x', hx, hfx⟩ := (pullUp_alpha hA (hfg.mono hΓ)).snapErasure hcov
      exact ⟨x', hx, .bot rfl rfl hfx (hcomp.trans (hx.compat hD (hw.toWF hc))) nofun⟩
  case mutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.mutLoan_iff.mp hw) hw' hc.2 hc' Γ₂ A₂ hΓ hA F G
          y' hcov hE
      exact ⟨_, .mutLoan hx, .mutLoanDeadLeft rfl rfl (by decide) (hΓ.lftDead hdead) hs⟩
  case shrLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.shrLoan_iff.mp hw) hw' hc.2 hc' Γ₂ A₂ hΓ hA F G
          y' hcov hE
      exact ⟨_, .shrLoanKeep hx, .shrLoanDeadLeft rfl rfl (by decide) (hΓ.lftDead hdead) hs⟩
  case mutLoanRight =>
    /- The source is closed, so its erasure stays forgettable. -/
    intros; intros; rename_i Γ' A' _ _ α τ τ' he₀ he₁ _ hfg ih _ hw hw' hc hc'
    subst he₀ he₁
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
    obtain ⟨τ₁, he₁, hs₁⟩ := he.transfer_kill hD α
      ((Value.WellFormedL.mutLoan_iff.mp hw').toWF hc'.2)
    obtain ⟨x₁, hx₁, hs⟩ := ih hw (Value.WellFormedL.mutLoan_iff.mp hw') hc hc'.2
      (Γ₂.kill α) A₂ (hΓ.kill α) (pullUp_kill α hA) F G τ₁ (hcov.kill α) he₁
    obtain ⟨x', hx', hs'⟩ := hx₁.transfer_unkill hD α (hw.toWF hc)
    have hfx : Forgettable D Δ Γ₂ G true x' :=
      hx'.forgettable hD hw hc (hfg.mono hΓ).change_alpha_inside
    exact ⟨x', hx', .mutLoanRight rfl rfl (by decide) ((hs' G).transRule (hs.transRule (hs₁ G)))
        hfx⟩
  case mutLoanSame =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih hw (Value.WellFormedL.mutLoan_iff.mp hw') hc hc'.2 Γ₂ A₂ hΓ hA F G
          τ'' hcov he
      exact ⟨x', hx, .mutLoanSame rfl rfl hs⟩
  case shrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ' := Value.WellFormedL.shrLoan_iff.mp hw'
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨x', hx, .shrLoanRight rfl rfl hs⟩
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
      · exact ⟨_, .refl, .adt rfl rfl hd hlenα hlft₂ hlenτ hargs₂⟩
      · obtain rfl := hd.unique hd'
        have hwa := Value.WellFormedL.adt_iff.mp hw
        have hwa' := Value.WellFormedL.adt_iff.mp hw'
        simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
        obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
        obtain rfl := hd.unique hd₁
        have hcons := hD.consistent hd
        have hshape : τs.map Value.shape = τs'.map Value.shape := by
          refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
          simp only [List.getElem_map]
          exact (hargs j (by simpa using hj)).toShape
        have hok : SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenτd, by omega, hwa.2, hwa'.2, hshape, hc.2, hc'.2⟩
        have hokC : SubstWfOkC D T_d Δ τs τs' :=
          SubstWfOkC.of_positional hok
            (fun v hv => (hwa.2 v hv).toWF (hc.2 v hv))
            (fun v hv => (hwa'.2 v hv).toWF (hc'.2 v hv))
            hcons.2.2.2.2.2.2.1
        have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.2.2.1 hlenα hlft₂
        have hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
            SubtypeV D Δ Γ₂ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
              (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
          fun hv => hv.variance.substDecl (fun a ha => hv.fnv a ha) hshape hlftB
            (TypeDecl.tyArg_bridge hcons.2.2.2.2.2.2.1 hlenτ hargs₂) hokC hv.wf hv.arity hv.noEmpty
        have hargsD : ∀ j (hj : j < T_d.typeVars.length),
            .covariant ≤ (T_d.typeVars[j]).variance →
            ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ₂ F (tyD T_d τs' j hj) b' →
            ∃ a', SnapErasure D Γ₂ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ₂ G a' b' := by
          intro j hj hle F G b' hE
          simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.2.1 hj,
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
        have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
            (T_d.fieldTypes 0 βs υs []).length = (T_d.ctor 0).fields.length := by
          simp [TypeDecl.fieldTypes]
        obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := (T_d.ctor 0).fields.length)
          (P := fun k x => ∀ hk : k < (T_d.ctor 0).fields.length,
            SnapErasure D Γ₂ F
              (((T_d.ctor 0).fields[k]).substDecl T_d (αs.map LftVar.ofOpt) τs) x ∧
            Subtype D Δ Γ₂ G x (υs[k]'(by rw [← hlen, hlf]; exact hk)))
          (fun k hk => by
            have hv : WfDeclTy D .covariant T_d ((T_d.ctor 0).fields[k]) :=
              ⟨hD.wfVarianceCond hd _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk),
                hD.ctor_wellFormed hd 0 (List.getElem_mem hk),
                hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk),
                hD.ctor_lftScoped hd 0 hex (List.getElem_mem hk),
                hD.ctor_fnVars hd 0 (List.getElem_mem hk)⟩
            obtain ⟨x, hx, hs⟩ := SnapErasure.pullback_substDecl hD hokC hlftB hsub hargsD
              (he k (by rw [hlf]; exact hk)) (by simp [TypeDecl.fieldTypes_of_ctorExists_nil hex]) hv
              SnapErasure.subsumed_self G
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        refine ⟨.cons T 0 τs xs, .unfold hd hone hex (by omega) (by rw [hxs, hlf])
          (fun k hk => ?_), .cons rfl rfl hlenτ (fun j hj => ?_)
            (by rw [hxs, ← hlen, hlf]) (fun k hk => (hP k hk (by omega)).2)⟩
        · rw [hlf] at hk
          simp only [TypeDecl.fieldTypes_of_ctorExists_nil hex, List.getElem_map]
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
      have hwυ := (Value.WellFormedL.cons_iff.mp hw).2.2
      have hwυ' := (Value.WellFormedL.cons_iff.mp hw').2.2
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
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
  case consAdt =>
    intros; intros
    rename_i T T_d n αs' τs τs' υs τf he0 he1 hd hlenα hlenτ hargs hn hex hfields hlenυ _ ihυ
      hw hw' hc hc'
    subst he0 he1 hfields
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    have hwυ := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hwadt := hw'.toLayout hc'
    have hwadtW := hw'.toWF hc'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    have hfw : ∀ k (hk : k < (T_d.fieldTypes n αs' τs' []).length),
        ((T_d.fieldTypes n αs' τs' [])[k]).WellFormedL D Δ ∧
          ((T_d.fieldTypes n αs' τs' [])[k]).ClosedIn [] := fun k hk =>
      ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk,
        (TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _⟩
    rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, -, hlenα', rfl, hlen, he⟩
    · obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x ((T_d.fieldTypes n αs' τs' [])[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov .refl
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .consAdt rfl rfl hd hlenα hlenτ hargs hn hex rfl (by omega)
          (fun k hk => (hP k hk (by omega)).2)⟩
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
      rename_i T T_d αs τs τs' υs τf he0 he1 hd hlenα hone hex hlenτ hargs hf hlenυ _ ihυ
        hw hw' hc hc'
      subst he0 he1 hf
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ' := (Value.WellFormedL.cons_iff.mp hw').2.2
      have hwadt := hw.toLayout hc
      have hwadtW := hw.toWF hc
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs []).length)
        (P := fun k x => ∀ hk : k < (T_d.fieldTypes 0 αs τs []).length,
          SnapErasure D Γ₂ F (T_d.fieldTypes 0 αs τs [])[k] x ∧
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
      obtain ⟨_, _, _, hw₁⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hw₁] at hE
      rw [hE.inv_fnPtr, ← hw₁]
      exact ⟨_, .refl,
        (SubtypeM.fnPtr (Α := G) hγ hΓ_fb he₀ he₁ hlen hfr hC'cl hΓ' hδ hΓ₃ hιlen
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
      exact ⟨y', hE, .refl rfl⟩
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
      obtain ⟨-, -, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨-, -, hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hw'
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
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (Value.WellFormedL.mutLoan_iff.mp hw') hc.2 hc'.2 Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .mutLoan hx, .mutLoan rfl rfl (hΓ.lftLe hle) hs⟩
  case fnShrLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ := Value.WellFormedL.shrLoan_iff.mp hw
      have hwτ' := Value.WellFormedL.shrLoan_iff.mp hw'
      have hle₂ := hΓ.lftLe hle
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hwτ hwτ' hc.2 hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨_, .shrLoanKeep hx, .shrLoan rfl rfl hle₂ hs⟩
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
      obtain ⟨px, hpx, hs⟩ := ihp (Value.WellFormedL.resBorrow_iff.mp hw).2.1
        (Value.WellFormedL.resBorrow_iff.mp hw').2.1 hc.2.1 hc'.2.1 Γ₂ _ hΓ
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
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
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
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormedL.box_iff.mp hw)
        (Value.WellFormedL.box_iff.mp hw') hc hc' Γ₂ A₂ hΓ hA F G τ'' hcov he
      exact ⟨_, .box hx, .box rfl rfl hs⟩
  case fnTuple =>
      intros; intros; rename_i τs τs' he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_tuple
      have hwτ := Value.WellFormedL.tuple_iff.mp hw
      have hwτ' := Value.WellFormedL.tuple_iff.mp hw'
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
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
      intros; intros; rename_i he₀ he₁ hfg hcomp _ _ hw _ hc _
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [hE.inv_bot]
      obtain ⟨x', hx, hfx⟩ := (pullUp_alpha hA (hfg.mono hΓ)).snapErasure hcov
      exact ⟨x', hx, .bot rfl rfl hfx (hcomp.trans (hx.compat hD (hw.toWF hc))) nofun⟩
  case fnMutLoanSame =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih hw (Value.WellFormedL.mutLoan_iff.mp hw') hc hc'.2 Γ₂ A₂ hΓ hA F G
          τ'' hcov he
      exact ⟨x', hx, .mutLoanSame rfl rfl hs⟩
  case fnShrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      have hwτ' := Value.WellFormedL.shrLoan_iff.mp hw'
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hw hwτ' hc hc'.2 Γ₂ _ hΓ (pullUp_insert hA) F _ τ''
          (hcov.insert_keep _) he
        exact ⟨x', hx, .shrLoanRight rfl rfl hs⟩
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
      · exact ⟨_, .refl, .adt rfl rfl hd hlenα hlft₂ hlenτ hargs₂⟩
      · obtain rfl := hd.unique hd'
        have hwa := Value.WellFormedL.adt_iff.mp hw
        have hwa' := Value.WellFormedL.adt_iff.mp hw'
        simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
        obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
        obtain rfl := hd.unique hd₁
        have hcons := hD.consistent hd
        have hshape : τs.map Value.shape = τs'.map Value.shape := by
          refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
          simp only [List.getElem_map]
          exact (hargs j (by simpa using hj)).toShape
        have hok : SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenτd, by omega, hwa.2, hwa'.2, hshape, hc.2, hc'.2⟩
        have hokC : SubstWfOkC D T_d Δ τs τs' :=
          SubstWfOkC.of_positional hok
            (fun v hv => (hwa.2 v hv).toWF (hc.2 v hv))
            (fun v hv => (hwa'.2 v hv).toWF (hc'.2 v hv))
            hcons.2.2.2.2.2.2.1
        have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.2.2.1 hlenα hlft₂
        have hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
            SubtypeV D Δ Γ₂ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
              (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
          fun hv => hv.variance.substDecl (fun a ha => hv.fnv a ha) hshape hlftB
            (TypeDecl.tyArg_bridge hcons.2.2.2.2.2.2.1 hlenτ hargs₂) hokC hv.wf hv.arity hv.noEmpty
        have hargsD : ∀ j (hj : j < T_d.typeVars.length),
            .covariant ≤ (T_d.typeVars[j]).variance →
            ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ₂ F (tyD T_d τs' j hj) b' →
            ∃ a', SnapErasure D Γ₂ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ₂ G a' b' := by
          intro j hj hle F G b' hE
          simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.2.1 hj,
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
        have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
            (T_d.fieldTypes 0 βs υs []).length = (T_d.ctor 0).fields.length := by
          simp [TypeDecl.fieldTypes]
        obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := (T_d.ctor 0).fields.length)
          (P := fun k x => ∀ hk : k < (T_d.ctor 0).fields.length,
            SnapErasure D Γ₂ F
              (((T_d.ctor 0).fields[k]).substDecl T_d (αs.map LftVar.ofOpt) τs) x ∧
            Subtype D Δ Γ₂ G x (υs[k]'(by rw [← hlen, hlf]; exact hk)))
          (fun k hk => by
            have hv : WfDeclTy D .covariant T_d ((T_d.ctor 0).fields[k]) :=
              ⟨hD.wfVarianceCond hd _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk),
                hD.ctor_wellFormed hd 0 (List.getElem_mem hk),
                hD.ctor_noEmptyLifetime hd 0 (List.getElem_mem hk),
                hD.ctor_lftScoped hd 0 hex (List.getElem_mem hk),
                hD.ctor_fnVars hd 0 (List.getElem_mem hk)⟩
            obtain ⟨x, hx, hs⟩ := SnapErasure.pullback_substDecl hD hokC hlftB hsub hargsD
              (he k (by rw [hlf]; exact hk)) (by simp [TypeDecl.fieldTypes_of_ctorExists_nil hex]) hv
              SnapErasure.subsumed_self G
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        refine ⟨.cons T 0 τs xs, .unfold hd hone hex (by omega) (by rw [hxs, hlf])
          (fun k hk => ?_), .cons rfl rfl hlenτ (fun j hj => ?_)
            (by rw [hxs, ← hlen, hlf]) (fun k hk => (hP k hk (by omega)).2)⟩
        · rw [hlf] at hk
          simp only [TypeDecl.fieldTypes_of_ctorExists_nil hex, List.getElem_map]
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
      have hwυ := (Value.WellFormedL.cons_iff.mp hw).2.2
      have hwυ' := (Value.WellFormedL.cons_iff.mp hw').2.2
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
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
    rename_i T T_d n αs' τs τs' υs τf he0 he1 hd hlenα hlenτ hargs hn hex hfields hlenυ _ ihυ
      hw hw' hc hc'
    subst he0 he1 hfields
    intro Γ₂ A₂ hΓ hA F G y' hcov hE
    have hwυ := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hwadt := hw'.toLayout hc'
    have hwadtW := hw'.toWF hc'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    have hfw : ∀ k (hk : k < (T_d.fieldTypes n αs' τs' []).length),
        ((T_d.fieldTypes n αs' τs' [])[k]).WellFormedL D Δ ∧
          ((T_d.fieldTypes n αs' τs' [])[k]).ClosedIn [] := fun k hk =>
      ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk,
        (TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _⟩
    rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, -, hlenα', rfl, hlen, he⟩
    · obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D Γ₂ F υs[k] x ∧
          Subtype D Δ Γ₂ G x ((T_d.fieldTypes n αs' τs' [])[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hwυ _ (List.getElem_mem hk))
            (hfw k (by omega)).1 (hc.2 _ (List.getElem_mem hk)) (hfw k (by omega)).2
            Γ₂ A₂ hΓ hA F G _ hcov .refl
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .consAdt rfl rfl hd hlenα hlenτ hargs hn hex rfl (by omega)
          (fun k hk => (hP k hk (by omega)).2)⟩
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
      rename_i T T_d αs τs τs' υs τf he0 he1 hd hlenα hone hex hlenτ hargs hf hlenυ _ ihυ
        hw hw' hc hc'
      subst he0 he1 hf
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hwυ' := (Value.WellFormedL.cons_iff.mp hw').2.2
      have hwadt := hw.toLayout hc
      have hwadtW := hw.toWF hc
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs []).length)
        (P := fun k x => ∀ hk : k < (T_d.fieldTypes 0 αs τs []).length,
          SnapErasure D Γ₂ F (T_d.fieldTypes 0 αs τs [])[k] x ∧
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
      obtain ⟨_, _, _, hw₁⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₁
      intro Γ₂ A₂ hΓ _ F G y' _ hE
      rw [hw₁] at hE
      rw [hE.inv_fnPtr, ← hw₁]
      exact ⟨_, .refl,
        (SubtypeM.fnPtr (m := .regular) (Α := G) hγ hΓ_fb he₀ he₁ hlen hfr hC'cl hΓ' hδ hΓ₃ hιlen
            hιlive
          hCcl hsat hin hout).mono hΓ⟩
  case fnIfThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀ he₁
      intro Γ₂ A₂ hΓ hA F G y' hcov hE
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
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
    {y y' : Value} (h : SnapErasure D Γ F y y') :
    y.LCv [] → SnapErasure D Γ F (y.sanitize []) (y'.sanitize []) := by
  induction h with
  | refl => exact fun _ => .refl
  | tuple hlen _ ih =>
      intro hl
      simp only [Value.LCv, Values.LCv_iff] at hl
      simp only [Value.sanitize]
      refine .tuple (by simpa using hlen) fun i hi => ?_
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (hl _ (List.getElem_mem _))
  | mutBorrow _ ih =>
      intro hl
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .mutBorrow (ih hl.2.2)
  | mutLoan _ ih =>
      intro hl
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .mutLoan (ih hl.2)
  | shrLoanKeep _ ih =>
      intro hl
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .shrLoanKeep (ih hl.2)
  | shrLoanDrop hs _ ih =>
      intro hl
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .shrLoanDrop hs (ih hl.2)
  | resBorrow _ ih =>
      intro hl
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .resBorrow (ih hl.2.1)
  | resLoan _ _ ihc ihf =>
      intro hl
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .resLoan (ihc hl.2.2.1) (ihf hl.2.2.2.2)
  | box _ ih =>
      intro hl
      simp only [Value.sanitize]
      exact .box (ih hl)
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro hl
      simp only [Value.sanitize, LftVar.map_sanitize_ofOpt]
      have hfs := TypeDecl.sanitize_fieldTypes hD hd 0 αs τs
      refine .unfold hd hone hex (by simpa using hlenα) (by rw [← hfs]; simpa using hlen)
        fun k hk => ?_
      have hk' : k < (T_d.fieldTypes 0 αs τs []).length := by
        rw [← hfs] at hk
        simpa using hk
      have hx : (T_d.fieldTypes 0 αs (τs.map (Value.sanitize [])) [])[k]
          = ((T_d.fieldTypes 0 αs τs [])[k]).sanitize [] := by
        simp only [← hfs, List.getElem_map]
      rw [hx, List.getElem_map]
      exact ih k hk' (TypeDecl.fieldTypes_LCv hD hd hl.2 k hk')
  | cons hlen _ ih =>
      intro hl
      have hυ := Values.LCv_iff.mp hl
      simp only [Value.sanitize]
      refine .cons (by simpa using hlen) fun k hk => ?_
      simp only [List.getElem_map]
      exact ih k (by simpa using hk) (hυ _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hl
      simp only [Value.sanitize]
      exact .ifThenElse (ih₀ hl.1) (ih₁ hl.2)

/-- An erasure of the sanitization of a value closed outside its layout
    annotations is the sanitization of an erasure of the value. -/
theorem SnapErasure.desanitize {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet}
    {s e : Value} (h : SnapErasure D Γ F s e) :
    ∀ {x : Value}, x.LCv [] → x.sanitize [] = s →
      ∃ x', SnapErasure D Γ F x x' ∧ x'.sanitize [] = e := by
  induction h with
  | refl => exact fun {x} _ hs => ⟨x, .refl, hs⟩
  | @tuple F es es' hlen _ ih =>
      intro x hl hs
      cases x with
      | tuple xs =>
          simp only [Value.sanitize, Value.tuple.injEq] at hs
          subst hs
          simp only [Value.LCv, Values.LCv_iff] at hl
          simp only [List.length_map] at hlen
          obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := xs.length)
            (P := fun i y => ∀ hi : i < xs.length, SnapErasure D Γ F xs[i] y ∧
              y.sanitize [] = es'[i]'(by omega))
            (fun i hi => by
              obtain ⟨y, hy, hye⟩ := ih i (by simpa using hi) (hl _ (List.getElem_mem hi))
                (by simp only [List.getElem_map])
              exact ⟨y, fun _ => ⟨hy, hye⟩⟩)
          refine ⟨.tuple ys, .tuple hys.symm fun i hi => (hP i (by omega) hi).1, ?_⟩
          simp only [Value.sanitize, Value.tuple.injEq]
          refine List.ext_getElem (by simp only [List.length_map]; omega) fun i h₁ _ => ?_
          simp only [List.getElem_map]
          exact (hP i (by simpa using h₁) (by simp only [List.length_map] at h₁; omega)).2
      | lit | var | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @mutBorrow F α p c c' _ ih =>
      intro x hl hs
      cases x with
      | mutBorrow a p₀ c₀ =>
          simp only [Value.sanitize, Value.mutBorrow.injEq] at hs
          obtain ⟨ha, hp, hc⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨c₁, hc₁, hce⟩ := ih hl.2.2 hc
          refine ⟨.mutBorrow α p₀ c₁, .mutBorrow hc₁, ?_⟩
          simp only [Value.sanitize, LftVar.sanitize_bind_free, hp, hce]
      | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @mutLoan F α τ τ' _ ih =>
      intro x hl hs
      cases x with
      | mutLoan a t =>
          simp only [Value.sanitize, Value.mutLoan.injEq] at hs
          obtain ⟨ha, ht⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨t₁, ht₁, hte⟩ := ih hl.2 ht
          refine ⟨.mutLoan α t₁, .mutLoan ht₁, ?_⟩
          simp only [Value.sanitize, LftVar.sanitize_bind_free, hte]
      | lit | var | tuple | mutBorrow | shrBorrow | shrLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @shrLoanKeep F δ τ τ' _ ih =>
      intro x hl hs
      cases x with
      | shrLoan a t =>
          simp only [Value.sanitize, Value.shrLoan.injEq] at hs
          obtain ⟨ha, ht⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨t₁, ht₁, hte⟩ := ih hl.2 ht
          refine ⟨.shrLoan δ t₁, .shrLoanKeep ht₁, ?_⟩
          simp only [Value.sanitize, LftVar.sanitize_bind_free, hte]
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @shrLoanDrop F δ τ τ' hsub _ ih =>
      intro x hl hs
      cases x with
      | shrLoan a t =>
          simp only [Value.sanitize, Value.shrLoan.injEq] at hs
          obtain ⟨ha, ht⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          subst ha
          obtain ⟨t₁, ht₁, hte⟩ := ih hl.2 ht
          exact ⟨t₁, .shrLoanDrop hsub ht₁, hte⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resBorrow | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @resBorrow F α β p p' f _ ih =>
      intro x hl hs
      cases x with
      | resBorrow a p₀ b f₀ =>
          simp only [Value.sanitize, Value.resBorrow.injEq] at hs
          obtain ⟨ha, hp, hb, hf⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          rw [LftVar.sanitize_of_LC hl.2.2.1] at hb
          subst ha hb
          obtain ⟨p₁, hp₁, hpe⟩ := ih hl.2.1 hp
          refine ⟨.resBorrow α p₁ β f₀, .resBorrow hp₁, ?_⟩
          simp only [Value.sanitize, LftVar.sanitize_bind_free, hpe, hf]
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @resLoan F α β p c c' f f' _ _ ihc ihf =>
      intro x hl hs
      cases x with
      | resLoan a p₀ c₀ b f₀ =>
          simp only [Value.sanitize, Value.resLoan.injEq] at hs
          obtain ⟨ha, hp, hc, hb, hf⟩ := hs
          rw [LftVar.sanitize_of_LC hl.1] at ha
          rw [LftVar.sanitize_of_LC hl.2.2.2.1] at hb
          subst ha hb
          obtain ⟨c₁, hc₁, hce⟩ := ihc hl.2.2.1 hc
          obtain ⟨f₁, hf₁, hfe⟩ := ihf hl.2.2.2.2 hf
          refine ⟨.resLoan α p₀ c₁ β f₁, .resLoan hc₁ hf₁, ?_⟩
          simp only [Value.sanitize, LftVar.sanitize_bind_free, hp, hce, hfe]
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | box | adt
      | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @box F τ τ' _ ih =>
      intro x hl hs
      cases x with
      | box t =>
          simp only [Value.sanitize, Value.box.injEq] at hs
          obtain ⟨t₁, ht₁, hte⟩ := ih (x := t) hl hs
          exact ⟨.box t₁, .box ht₁, by simp only [Value.sanitize, hte]⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @unfold F T T_d αs τs υs hd hone hex hlenα hlen _ ih =>
      intro x hl hs
      cases x with
      | adt T₀ as ts =>
          simp only [Value.sanitize, Value.adt.injEq] at hs
          obtain ⟨rfl, has, hts⟩ := hs
          have has' : as = αs.map LftVar.ofOpt := by
            rw [← has]
            exact ((List.map_congr_left (g := id)
              fun α hα => LftVar.sanitize_of_LC (hl.1 α hα)).trans (List.map_id _)).symm
          subst has'
          have hfs := TypeDecl.sanitize_fieldTypes hD hd 0 αs ts
          rw [hts] at hfs
          have hlf : (T_d.fieldTypes 0 αs ts []).length = (T_d.fieldTypes 0 αs τs []).length := by
            rw [← hfs, List.length_map]
          obtain ⟨us, hus, hP⟩ := SnapErasure.exists_list
            (n := (T_d.fieldTypes 0 αs ts []).length)
            (P := fun k u => ∀ hk : k < (T_d.fieldTypes 0 αs ts []).length,
              SnapErasure D Γ F (T_d.fieldTypes 0 αs ts [])[k] u ∧
                u.sanitize [] = υs[k]'(by omega))
            (fun k hk => by
              obtain ⟨u, hu, hue⟩ := ih k (by omega)
                (TypeDecl.fieldTypes_LCv hD hd hl.2 k hk)
                (by simp only [← hfs, List.getElem_map])
              exact ⟨u, fun _ => ⟨hu, hue⟩⟩)
          refine ⟨.cons T₀ 0 ts us, .unfold hd hone hex hlenα
            (by omega) fun k hk => (hP k (by omega) hk).1, ?_⟩
          simp only [Value.sanitize, Value.cons.injEq, true_and]
          refine ⟨hts, List.ext_getElem (by simp only [List.length_map]; omega)
            fun k h₁ _ => ?_⟩
          simp only [List.getElem_map]
          exact (hP k (by simp only [List.length_map] at h₁; omega) (by simp only [List.length_map] at h₁; omega)).2
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | cons | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @cons F T n τs υs υs' hlen _ ih =>
      intro x hl hs
      cases x with
      | cons T₀ n₀ ts us =>
          simp only [Value.sanitize, Value.cons.injEq] at hs
          obtain ⟨rfl, rfl, hts, hus⟩ := hs
          subst hus
          have hυ := Values.LCv_iff.mp hl
          simp only [List.length_map] at hlen
          obtain ⟨vs, hvs, hP⟩ := SnapErasure.exists_list (n := us.length)
            (P := fun k v => ∀ hk : k < us.length, SnapErasure D Γ F us[k] v ∧
              v.sanitize [] = υs'[k]'(by omega))
            (fun k hk => by
              obtain ⟨v, hv, hve⟩ := ih k (by simpa using hk) (hυ _ (List.getElem_mem hk))
                (by simp only [List.getElem_map])
              exact ⟨v, fun _ => ⟨hv, hve⟩⟩)
          refine ⟨.cons T₀ n₀ ts vs, .cons hvs.symm fun k hk => (hP k (by omega) hk).1, ?_⟩
          simp only [Value.sanitize, Value.cons.injEq, true_and]
          refine ⟨hts, List.ext_getElem (by simp only [List.length_map]; omega)
            fun k h₁ _ => ?_⟩
          simp only [List.getElem_map]
          exact (hP k (by simpa using h₁) (by simp only [List.length_map] at h₁; omega)).2
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | bot | fnPtr | symbolic | ifThenElse => simp [Value.sanitize] at hs
  | @ifThenElse F s τ₀ τ₁ τ₀' τ₁' _ _ ih₀ ih₁ =>
      intro x hl hs
      cases x with
      | ifThenElse s₀ t₀ t₁ =>
          simp only [Value.sanitize, Value.ifThenElse.injEq] at hs
          obtain ⟨rfl, h₀, h₁⟩ := hs
          obtain ⟨u₀, hu₀, he₀⟩ := ih₀ hl.1 h₀
          obtain ⟨u₁, hu₁, he₁⟩ := ih₁ hl.2 h₁
          exact ⟨.ifThenElse s₀ u₀ u₁, .ifThenElse hu₀ hu₁,
            by simp only [Value.sanitize, he₀, he₁]⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | cons | bot | fnPtr | symbolic => simp [Value.sanitize] at hs

theorem Subtype.erasure_pullback {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {A : LftSet} {x y : Value} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormed D Δ) {F G : LftSet} {y' : Value}
    (hc : LftCovers Γ A F G) (hE : SnapErasure D Γ F y y') :
    ∃ x', SnapErasure D Γ F x x' ∧ Subtype D Δ Γ G x' y' := by
  have hl₀ : x.Closed := hw.closed
  have hw₁ := h.wf_fwd hD hw
  have hl₁ : y.Closed := hw₁.closed
  have hly' : y'.Closed := hE.lc hD hl₁
  obtain ⟨e, he, hse⟩ := Subtype.erasure_pullbackSanitized hD h hw.toL hw₁.toL hl₀ hl₁
    Γ A (Ctx.Le.refl Γ) (fun β hβ => Or.inl hβ) F G _ hc
    (hE.sanitize hD hl₁.toLCv)
  rw [Value.sanitize_of_LC x [] hl₀] at he
  rw [Value.sanitize_of_LC y' [] hly'] at hse
  exact ⟨e, he, hse⟩

/-! ### Validity of lifetimes -/

/-- Pointwise transport of `Values.AllValidLifetimes` between two lists of equal
    length. -/
theorem Values.allValidLifetimes_of_getElem {Γ : LftCtx} {xs ys : List Value}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), xs[i].AllValidLifetimes Γ →
      (ys[i]'(by omega)).AllValidLifetimes Γ)
    (hx : Values.AllValidLifetimes Γ xs) : Values.AllValidLifetimes Γ ys := by
  rw [Values.allValidLifetimes_iff] at hx ⊢
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  exact h i (by omega) (hx _ (List.getElem_mem _))

/-- An erasure mentions no lifetime the erased value does not: it only drops
    shared loans and unfolds ADTs, whose instantiated field types are live
    whenever the ADT is. -/
theorem SnapErasure.allValidLifetimes {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {F : LftSet} {x x' : Value} (h : SnapErasure D Γ F x x') :
    ∀ Γ' : LftCtx, x.AllValidLifetimes Γ' → x'.AllValidLifetimes Γ' := by
  induction h with
  | refl => exact fun _ hv => hv
  | tuple hlen _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_tuple] at hv ⊢
      exact Values.allValidLifetimes_of_getElem hlen (fun i hi => ih i hi Γ') hv
  | mutBorrow _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_mutBorrow] at hv ⊢
      exact ⟨hv.1, hv.2.1, ih Γ' hv.2.2⟩
  | mutLoan _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_mutLoan] at hv ⊢
      exact ⟨hv.1, ih Γ' hv.2⟩
  | shrLoanKeep _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_shrLoan] at hv ⊢
      exact ⟨hv.1, ih Γ' hv.2⟩
  | shrLoanDrop _ _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_shrLoan] at hv
      exact ih Γ' hv.2
  | resBorrow _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_resBorrow] at hv ⊢
      exact ⟨hv.1, hv.2.1, ih Γ' hv.2.2.1, hv.2.2.2⟩
  | resLoan _ _ ihc ihf =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_resLoan] at hv ⊢
      exact ⟨hv.1, hv.2.1, hv.2.2.1, ihc Γ' hv.2.2.2.1, ihf Γ' hv.2.2.2.2⟩
  | box _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_box] at hv ⊢
      exact ih Γ' hv
  | unfold hd _ _ _ hlen _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_adt] at hv
      rw [Value.AllValidLifetimes_cons]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) Γ'
        (TypeDecl.fieldTypes_allLive hD hd
          (fun α hα => LftLiveOptV_ofOpt.mp (hv.1 _ (List.mem_map_of_mem hα))) (by simp) hv.2 0
          (List.getElem_mem _))
  | cons hlen _ ih =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_cons] at hv ⊢
      exact Values.allValidLifetimes_of_getElem hlen (fun i hi => ih i hi Γ') hv
  | ifThenElse _ _ ih₀ ih₁ =>
      intro Γ' hv
      rw [Value.AllValidLifetimes_ifThenElse] at hv ⊢
      exact ⟨ih₀ Γ' hv.1, ih₁ Γ' hv.2⟩

/-- An erasure mentions no free lifetime the erased value does not (the lifetimes of an
    unfolded ADT come from its lifetime and type arguments). -/
theorem SnapErasure.lifetimes_subset {D : DeclCtx} {Γ : LftCtx}
    {F : LftSet} {x x' : Value} (h : SnapErasure D Γ F x x') :
    x'.lifetimes ⊆ x.lifetimes := by
  induction h with
  | refl => exact subset_rfl
  | tuple hlen _ ih =>
      intro a ha
      simp only [Value.lifetimes, Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
        false_or] at ha ⊢
      obtain ⟨y, hy, hay⟩ := ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ⟨_, List.getElem_mem (hlen ▸ hi), ih i (hlen ▸ hi) hay⟩
  | mutBorrow _ ih =>
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (ih ha)
  | mutLoan _ ih =>
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (ih ha)
  | shrLoanKeep _ ih =>
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (ih ha)
  | shrLoanDrop _ _ ih =>
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih ha)
  | resBorrow _ ih =>
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ((ha | ha) | ha) | ha
      · exact Or.inl (Or.inl (Or.inl ha))
      · exact Or.inl (Or.inl (Or.inr (ih ha)))
      · exact Or.inl (Or.inr ha)
      · exact Or.inr ha
  | resLoan _ _ ihc ihf =>
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with (((ha | ha) | ha) | ha) | ha
      · exact Or.inl (Or.inl (Or.inl (Or.inl ha)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
      · exact Or.inl (Or.inl (Or.inr (ihc ha)))
      · exact Or.inl (Or.inr ha)
      · exact Or.inr (ihf ha)
  | box _ ih =>
      intro a ha
      simp only [Value.lifetimes] at ha ⊢
      exact ih ha
  | @unfold F T T_d αs τs υs _ _ _ _ hlen _ ih =>
      intro a ha
      simp only [Value.lifetimes, Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
        false_or] at ha
      obtain ⟨y, hy, hay⟩ := ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hfield := ih k (by omega) hay
      simp only [TypeDecl.fieldTypes, List.getElem_map] at hfield
      rcases Value.mem_substDecl_lifetimes _ hfield with hα | ⟨v, hv, hav⟩
      · simp only [List.append_nil, List.mem_map, List.mem_mapIdx] at hα
        obtain ⟨o, ⟨i, hi, rfl⟩, ho⟩ := hα
        have hsome : αs[i]? = some (some a) := by
          cases hαi : αs[i]? with
          | none => simp [hαi, LftVar.ofOpt] at ho
          | some o' =>
              cases o' with
              | none => simp [hαi, LftVar.ofOpt] at ho
              | some b => simp [hαi, LftVar.ofOpt] at ho; rw [ho]
        simp only [Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_map]
        refine Or.inl ⟨_, ⟨some a, List.mem_of_getElem? hsome, rfl⟩, ?_⟩
        simp [LftVar.ofOpt, LftVar.toFree?]
      · simp only [Value.lifetimes, Finset.mem_union, Values.mem_foldl_lifetimes_iff,
          Finset.notMem_empty, false_or]
        exact Or.inr ⟨v, hv, hav⟩
  | cons hlen _ ih =>
      intro a ha
      simp only [Value.lifetimes, Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
        false_or] at ha ⊢
      obtain ⟨y, hy, hay⟩ := ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ⟨_, List.getElem_mem (hlen ▸ hi), ih i (hlen ▸ hi) hay⟩
  | ifThenElse _ _ ih₀ ih₁ =>
      intro a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl (ih₀ ha)
      · exact Or.inr (ih₁ ha)

/-! ### The common form of L and GL, and its two readings -/

/-- **Guided erasure.** A subtyping at `A` factors, for any split of `A` between an
    erased index `F` and a residual index `G`, through an erasure of its source
    at `F` that lies below its target at `G`. This is `Subtype.erasure_pullback`
    read at the trivial erasure of the target. -/
theorem Subtype.guidedErasure {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {A F G : LftSet} {x y : Value} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormed D Δ) (hc : LftCovers Γ A F G) :
    ∃ e, SnapErasure D Γ F x e ∧ Subtype D Δ Γ G e y :=
  h.erasure_pullback hD hw hc .refl

/-- The instance of `Subtype.guidedErasure` that erases the whole index. -/
theorem Subtype.guidedErasure_self {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {F : LftSet} {x y : Value} (h : Subtype D Δ Γ F x y)
    (hw : x.WellFormed D Δ) :
    ∃ e, SnapErasure D Γ F x e ∧ Subtype D Δ Γ ∅ e y :=
  h.guidedErasure hD hw (fun a ha => Or.inl (SnapErasure.subsumed_self a ha))

/-- **Rollback view (L).** A subtyping at `F` factors through an erasure of its
    source at `F`, which is below the target at the empty index and a shared
    subtype of the source. -/
theorem Subtype.rollback_view {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {F : LftSet} {x y : Value} (h : Subtype D Δ Γ F x y)
    (hw : x.WellFormed D Δ) :
    ∃ r, Subtype D Δ Γ F x r ∧ Subtype D Δ Γ ∅ r y ∧ SharedSubtype D Δ Γ r x := by
  obtain ⟨r, hr, hs⟩ := h.guidedErasure_self hD hw
  exact ⟨r, hr.sound hD hw, hs, hr.shared hD hw Γ⟩

/-- **Guided erasure (GL)**, in the form the reserved-loan transport consumes: a
    content relaxation `τ ≤_F σ` factors through an erasure `e` of `τ` with
    `e ≤_∅ σ`, and `e` mentions no lifetime `τ` does not. -/
theorem Subtype.guidedErase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {F : LftSet}
    {τ σ : Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (h : Subtype D Δ Γ F τ σ) :
    ∃ e, Subtype D Δ Γ F τ e ∧ Subtype D Δ Γ ∅ e σ ∧
      (∀ Γ' : LftCtx, τ.AllValidLifetimes Γ' → e.AllValidLifetimes Γ') ∧
      e.lifetimes ⊆ τ.lifetimes := by
  obtain ⟨e, he, hs⟩ := h.guidedErasure_self hD hw
  exact ⟨e, he.sound hD hw, hs, he.allValidLifetimes hD, he.lifetimes_subset⟩

/-- **Erasure oracle.** One function erasing, at any index, any source towards any
    target: its result is always an erasure of the source, and lies below the
    target at `∅` whenever the source lies below it at the index. -/
theorem SnapErasure.exists_oracle {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx)
    (Γ : LftCtx) :
    ∃ E : LftSet → Value → Value → Value,
      (∀ F x y, SnapErasure D Γ F x (E F x y)) ∧
      ∀ F x y, Subtype D Δ Γ F x y → x.WellFormed D Δ →
        Subtype D Δ Γ ∅ (E F x y) y := by
  classical
  have h : ∀ (F : LftSet) (x y : Value), ∃ e, SnapErasure D Γ F x e ∧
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
