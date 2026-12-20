module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNRaiseNorm414
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReachedNorm410
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldExistsLink
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EstBelow

/-!
# DESC-TRACK: the tracked field descent, VIS-NO-HBV, INDEX-GOOD (round m460A, R4a)

`reports/bc3-wA-m460.md`, round R4a of `reports/bc3-wI-m457.md` (investigator m457I, kernel-checked
in `w4/.../Tests/M457IDescTrackScratch.lean`; moved here verbatim, plus `TgtAlong_m457I.head_unique`).

* `BC.Ty.TgtAlong_m457I` — the target node of the field type ALONG the descent's own source path
  (structural heads, loan congruences, source loan peels, target loan / reservation peels, `ite`,
  Subtype-Cons-Adt).
* `BC.SubtypeTF.FieldDescTr_m457I` / **`BC.SubtypeTF.fieldDescTr_m457I`** (DESC-TRACK) and
  `Value.fieldDescTr_of_wf_m457I` — `fieldDesc_fwv` with the target tracked (`TgtAlong_m457I`), the
  reached index bounded (`BC.LftSet.ArlBound`) and the source shared loans crossed bounded
  (`BC.Ty.SrcSLB_m457I`).
* `Env.HidBelowViewTr_m457I` and **`Env.visNoHbv_m457I`** (VIS-NO-HBV): no tracked
  HID-BELOW-VIEW below a VISIBLE unanchored fold on a pinnable path.
* `Env.ExitChainFPL_m457I` (the NRAISE-B chain over loan-spine paths), `Env.ReachedNormTr_m457I`,
  `Env.reachedNormTr_visible_m457I`.
* **`Env.alphaAt_good_nested_m457I`** (INDEX-GOOD): the LLBCα index at a node nested below a
  visible fold through loan spines is good.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Local copies (round m460A): `FoldDeadImage.lean` / `AnchorFree.lean` import `ExitLive.lean`
    transitively, which imports this file. -/

/-- The BC view of a folded value: its header's ADT type (`Value.toBC_adt_folded_fwv`). -/
theorem Value.toBC_adt_folded_m460A (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC =
      .adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC]
  congr 1
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, ← ih]
      simp

/-- **No anchor pair ends at an existential of an unanchored fold** (`Env.unanchored_no_anchor`). -/
theorem Env.unanchored_no_anchor_m460A {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {ηs : List Lifetime} (hf : (ηs, none) ∈ Ω.folds) {η : Lifetime} (hη : η ∈ ηs) :
    ∀ z, (z, η) ∉ Ω.anchors := by
  intro z hz
  obtain ⟨ηs', hf', hη'⟩ := Env.mem_anchors.mp hz
  have hnd := hhw.1
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  have hne : (ηs, (none : Option Lifetime)) ≠ (ηs', some z) := by simp
  have : Std.Symm (Function.onFun List.Disjoint fun x : List Lifetime × Option Lifetime => x.1) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hdis := hnd.2.forall hf hf' hne
  exact hdis hη hη'

/-- A folded value read in `Ω` is one of its folds (`EnvRead.mem_folds`). -/
theorem EnvRead.mem_folds_m460A {Ω : Env} {π : Path} {T : String} {n : Nat} {cons : Bool}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : EnvRead Ω π (.adt T n cons hdr τs vs ηs ζ φ)) :
    (ηs, ζ) ∈ Ω.folds := by
  cases h with
  | base hl hr =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
      exact List.mem_flatMap.mpr ⟨_, hmem, hr.folds_subset _ (by simp [Value.folds])⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

/-! ### The tracked target path -/

/-- Proof-only (m457I): **the target node `t` of `τ` along the SOURCE path `P`** of the field
    descent: structural heads consume a path element on both sides; a loan congruence
    (Subtype-MutableLoan / -SharedLoan) consumes `.loan` on both sides; a source loan peel
    (-Dead-Left, -SharedLoan-Subsumed) consumes `.loan` on the source only (`srcLoan`); the target
    peels (-MutableLoan-Right, -RightForget at a dead region, -SharedLoan-Right,
    -ReservedLoan-Right, -ReservedBorrow-Right) consume nothing; Subtype-Cons-Adt enters the
    instantiated field type of the target ADT. Extends `Ty.ArlPathAt` (structural sources) by the
    loan / `ite` steps. -/
inductive Ty.TgtAlong_m457I (D : DeclCtx) : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.TgtAlong_m457I D τ [] τ
  | box {τ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ P t → Ty.TgtAlong_m457I D (.box τ) (.deref :: P) t
  | tuple {τs : List Ty} {i : Nat} {τ t : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.TgtAlong_m457I D τ P t → Ty.TgtAlong_m457I D (.tuple τs) (.field i :: P) t
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ t : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.TgtAlong_m457I D υ P t →
      Ty.TgtAlong_m457I D (.cons T n τs υs) (.field k :: P) t
  | mutBorrow {α : Option LftVar} {τ_p τ_c t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ_c P t → Ty.TgtAlong_m457I D (.mutBorrow α τ_p τ_c) (.deref :: P) t
  | mutLoan {α : Option LftVar} {τ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ P t → Ty.TgtAlong_m457I D (.mutLoan α τ) (.loan :: P) t
  | shrLoan {α : Option LftVar} {τ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ P t → Ty.TgtAlong_m457I D (.shrLoan α τ) (.loan :: P) t
  | ite0 {s : SymbolicId} {τ₀ τ₁ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ₀ P t → Ty.TgtAlong_m457I D (.ifThenElse s τ₀ τ₁) (.field 0 :: P) t
  | ite1 {s : SymbolicId} {τ₀ τ₁ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ₁ P t → Ty.TgtAlong_m457I D (.ifThenElse s τ₀ τ₁) (.field 1 :: P) t
  | srcLoan {τ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ P t → Ty.TgtAlong_m457I D τ (.loan :: P) t
  | peelMut {α : Option LftVar} {τ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ P t → Ty.TgtAlong_m457I D (.mutLoan α τ) P t
  | peelShr {α : Option LftVar} {τ t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D τ P t → Ty.TgtAlong_m457I D (.shrLoan α τ) P t
  | peelRes {α β : Option LftVar} {τ_p τ_c τ_f t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D (.mutLoan β τ_f) P t →
      Ty.TgtAlong_m457I D (.resLoan α τ_p τ_c β τ_f) P t
  | peelRB {α β : Option LftVar} {τ_p τ_f t : Ty} {P : PathElems} :
      Ty.TgtAlong_m457I D (.mutBorrow β τ_f τ_p) P t →
      Ty.TgtAlong_m457I D (.resBorrow α τ_p β τ_f) P t
  | consAdt {T : String} {T_d : TypeDecl} {n k : Nat} {αs : List (Option Lifetime)}
      {τs : List Ty} {F t : Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → T_d.ctorExists n = [] → (T_d.fieldTypes n αs τs)[k]? = some F →
      Ty.TgtAlong_m457I D F P t →
      Ty.TgtAlong_m457I D (.adt T (αs.map LftVar.ofOpt) τs) (.field k :: P) t
  /-- Merge m638: a field of a present variant of a set of variants (Subtype-Cons-Variants), as
      `Ty.ArlPathAt.variants`. -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {m k : Nat}
      {υs : List Ty} {υ t : Ty} {P : PathElems} :
      Variants.lookup V m = some υs → υs[k]? = some υ → Ty.TgtAlong_m457I D υ P t →
      Ty.TgtAlong_m457I D (.variants T τs V) (.field k :: P) t
  /-- Round m639A: the field `k` of the variant `n` of a SOURCE set of variants (the source path's
      `.field n :: .field k`, `Ty.LoanAtFP.variants`), at the target node of that field in a
      structural target (`Ty.VariantsFieldStep_m638`: Subtype-Variants, -Variants-Adt,
      -Variants-Cons, -Variants-Struct). -/
  | srcVariants {T : String} {n k : Nat} {τ τ₀ t : Ty} {P : PathElems} :
      Ty.VariantsFieldStep_m638 D T n k τ τ₀ → Ty.TgtAlong_m457I D τ₀ P t →
      Ty.TgtAlong_m457I D τ (.field n :: .field k :: P) t

namespace Ty.TgtAlong_m457I

variable {D : DeclCtx}

/-- The structural / transparent target path of round 25–30 is a tracked target path. -/
theorem of_arlPathAt {τ t : Ty} {P : PathElems} (h : Ty.ArlPathAt D τ P t) :
    Ty.TgtAlong_m457I D τ P t := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .peelMut ih
  | shrLoan _ ih => exact .peelShr ih
  | resLoan _ ih => exact .peelRes ih
  | resBorrow _ ih => exact .peelRB ih
  | consAdt hd hex hF _ ih => exact .consAdt hd hex hF ih
  | variants hl hk _ ih => exact .variants hl hk ih

/-- A tracked target names only lifetimes of the type it is tracked in. -/
theorem lifetimes_subset {τ t : Ty} {P : PathElems} (h : Ty.TgtAlong_m457I D τ P t) :
    t.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [Ty.lifetimes] using ih
  | @tuple τs i τ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩)
  | mutBorrow _ ih | mutLoan _ ih | shrLoan _ ih | peelMut _ ih | peelShr _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | ite0 _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | srcLoan _ ih => exact ih
  | peelRes _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inr hx
  | peelRB _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | consAdt _ _ hF _ ih => exact ih.trans (Ty.ArlPathAt.fieldType_lifetimes_subset hF)
  | variants hl hk _ ih =>
      exact ih.trans fun x hx => Ty.mem_lifetimes_variants.mpr
        ⟨_, Variants.lookup_mem hl, _, List.mem_of_getElem? hk, hx⟩
  | srcVariants hst _ ih => exact ih.trans (Ty.VariantsFieldStep_m638.lifetimes_subset hst)

end Ty.TgtAlong_m457I

/-! ### The tracked index -/

namespace LftSet.ArlBound

/-- A filtered index is bounded by the index it filters. -/
theorem filterLe_m457I {Γ : LftCtx} {Α : LftSet} {τ : Ty} {a : Option Lifetime} :
    LftSet.ArlBound Γ Α τ (LftSet.filterLe Γ a Α) := by
  intro b hb
  obtain ⟨-, -, γ, hγ, hbγ⟩ := LftSet.mem_filterLe.mp hb
  exact ⟨γ, hbγ, .inl hγ⟩

/-- A bound below a child target lifts to the parent (the child's lifetimes are the parent's). -/
theorem lift_m457I {Γ : LftCtx} {Α Α₀ Α' : LftSet} {τ τ₀ : Ty}
    (h : LftSet.ArlBound Γ Α₀ τ₀ Α') (h₀ : LftSet.ArlBound Γ Α τ Α₀)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) : LftSet.ArlBound Γ Α τ Α' :=
  LftSet.ArlBound.trans h₀ h hs

end LftSet.ArlBound

/-! ### The source shared loans crossed (the LLBCα index along the path) -/

/-- Proof-only (m457I): **a source shared-loan lifetime is bounded**: dead, or below a member of the
    start index `Α` or a lifetime of the target `τ`. -/
def LftSet.SLB_m457I (Γ : LftCtx) (Α : LftSet) (τ : Ty) (x : Option Lifetime) : Prop :=
  LftDead Γ x ∨ ∃ y, LftLe Γ x y ∧ (y ∈ Α ∨ ∀ z, y = some z → z ∈ τ.lifetimes)

/-- Proof-only (m457I): **every shared loan of the source CROSSED on `P` (entered by `.loan`) has
    a bounded lifetime** — what makes the LLBCα index `Value.alphaAt` along the path good. -/
def Ty.SrcSLB_m457I (Γ : LftCtx) (Α : LftSet) (τ σ : Ty) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (x : Option Lifetime) (σ₁ : Ty), P = P₁ ++ .loan :: P₂ →
    Ty.LoanAtFP σ P₁ (.shrLoan (LftVar.ofOpt x) σ₁) → LftSet.SLB_m457I Γ Α τ x

theorem LftSet.SLB_m457I.lift {Γ : LftCtx} {Α Α₀ : LftSet} {τ τ₀ : Ty} {x : Option Lifetime}
    (h : LftSet.SLB_m457I Γ Α₀ τ₀ x) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) : LftSet.SLB_m457I Γ Α τ x := by
  rcases h with hd | ⟨y, hxy, hy | hy⟩
  · exact .inl hd
  · obtain ⟨δ, hyδ, hδ⟩ := hB y hy
    exact .inr ⟨δ, hxy.trans hyδ, hδ⟩
  · exact .inr ⟨y, hxy, .inr fun z hz => hs (hy z hz)⟩

theorem Ty.SrcSLB_m457I.nil {Γ : LftCtx} {Α : LftSet} {τ σ : Ty} :
    Ty.SrcSLB_m457I Γ Α τ σ [] := by
  intro P₁ P₂ x σ₁ h _
  simp at h

theorem Ty.SrcSLB_m457I.lift {Γ : LftCtx} {Α Α₀ : LftSet} {τ τ₀ σ : Ty} {P : PathElems}
    (h : Ty.SrcSLB_m457I Γ Α₀ τ₀ σ P) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) : Ty.SrcSLB_m457I Γ Α τ σ P :=
  fun P₁ P₂ x σ₁ hP hn => (h P₁ P₂ x σ₁ hP hn).lift hB hs

/-- One source step: the node itself (a shared loan entered by `.loan`) and the child's. -/
theorem Ty.SrcSLB_m457I.cons {Γ : LftCtx} {Α Α₀ : LftSet} {τ τ₀ σ σ₀ : Ty} {e : PathElem}
    {P : PathElems}
    (hhead : ∀ x σ₁, e = .loan → σ = .shrLoan (LftVar.ofOpt x) σ₁ → LftSet.SLB_m457I Γ Α τ x)
    (hinv : ∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n)
    (h : Ty.SrcSLB_m457I Γ Α₀ τ₀ σ₀ P) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) : Ty.SrcSLB_m457I Γ Α τ σ (e :: P) := by
  intro P₁ P₂ x σ₁ hP hn
  cases P₁ with
  | nil =>
      simp only [List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, -⟩ := hP
      exact hhead x σ₁ rfl hn.nil_inv.symm
  | cons e' P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      exact (h P₁ P₂ x σ₁ hP (hinv hn)).lift hB hs

/-- Two source steps: the variant and the field of a set of variants (no loan entered; round
    m639A). -/
theorem Ty.SrcSLB_m457I.consV {Γ : LftCtx} {Α Α₀ : LftSet} {τ τ₀ σ σ₀ : Ty} {n k : Nat}
    {P : PathElems}
    (hinv : ∀ {Q x}, Ty.LoanAtFP σ (.field n :: .field k :: Q) x → Ty.LoanAtFP σ₀ Q x)
    (h : Ty.SrcSLB_m457I Γ Α₀ τ₀ σ₀ P) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) : Ty.SrcSLB_m457I Γ Α τ σ (.field n :: .field k :: P) := by
  intro P₁ P₂ x σ₁ hP hn
  rcases P₁ with _ | ⟨e₁, _ | ⟨e₂, P₁⟩⟩
  · simp at hP
  · simp at hP
  · simp only [List.cons_append, List.cons.injEq] at hP
    obtain ⟨rfl, rfl, hP⟩ := hP
    exact (h P₁ P₂ x σ₁ hP (hinv hn)).lift hB hs

/-! ### DESC-TRACK: the tracked outcome and its two moves -/

/-- Proof-only (m457I): **DESC-TRACK** — `SubtypeTF.FieldDescRes_fwv` with, in both outcomes, the
    target node tracked along the descent's own path (`Ty.TgtAlong_m457I τ P t`, resp. at the prefix
    `P₁`) and the reached index bounded (`LftSet.ArlBound Γ Α τ Α'`: every member below a member of
    the start index `Α` or a lifetime of `τ`). -/
def SubtypeTF.FieldDescTr_m457I (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ t Α', SubtypeTF D Δ Γ Α' u t ∧ SubtypeTF.DescTgt_m186B D Δ τ t ∧
    Ty.TgtAlong_m457I D τ P t ∧ LftSet.ArlBound Γ Α τ Α' ∧ Ty.SrcSLB_m457I Γ Α τ σ P ∧
    ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧ SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    SubtypeTF.DescTgt_m186B D Δ τ t ∧ Ty.TgtAlong_m457I D τ P₁ t ∧
    LftSet.ArlBound Γ Α τ Α' ∧ Ty.SrcSLB_m457I Γ Α τ σ P₁ ∧
    ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ)

namespace SubtypeTF.FieldDescTr_m457I

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Forget the tracking. -/
theorem toRes {Α : LftSet} {σ τ u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ P u) :
    SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs, ht, -, -, -, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, -, -, -, hr⟩
  · exact .inl ⟨t, Β, hs, ht, hr⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hr⟩

/-- Through a target peel (no path element): the source unchanged, the rebuild composed. -/
theorem peel {Α Α' : LftSet} {σ τ τ' u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescTr_m457I D Δ Γ Α' σ τ' P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ' Q t → Ty.TgtAlong_m457I D τ Q t)
    (hs : τ'.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α')
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s τ' → SubtypeTF D Δ Γ Α s τ) :
    SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hr⟩
  · exact .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs, hS.lift hB hs,
      fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      hS.lift hB hs, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩

/-- Through a source step `e` into the child `σ₀` (a congruence or a source peel). -/
theorem down {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h : SubtypeTF.FieldDescTr_m457I D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (e :: Q) t)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hhead : ∀ x σ₁, e = .loan → σ = .shrLoan (LftVar.ofOpt x) σ₁ → LftSet.SLB_m457I Γ Α τ x)
    (hinv : ∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (e :: Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (e :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ (e :: P) u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hr⟩
  · refine .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      Ty.SrcSLB_m457I.cons hhead hinv hS hB hs, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj, hτ.trans ht, hT hT',
      hB'.lift_m457I hB hs, Ty.SrcSLB_m457I.cons hhead hinv hS hB hs, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

/-- Through the two source steps into a field of a present variant of a set of variants (round
    m639A). -/
theorem downV_m639 {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {n k : Nat} {P : PathElems}
    (h : SubtypeTF.FieldDescTr_m457I D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (.field n :: .field k :: Q) t)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hinv : ∀ {Q x}, Ty.LoanAtFP σ (.field n :: .field k :: Q) x → Ty.LoanAtFP σ₀ Q x)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (.field n :: .field k :: Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (.field n :: .field k :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ (.field n :: .field k :: P) u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hr⟩
  · refine .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      Ty.SrcSLB_m457I.consV hinv hS hB hs, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨.field n :: .field k :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj,
      hτ.trans ht, hT hT', hB'.lift_m457I hB hs, Ty.SrcSLB_m457I.consV hinv hS hB hs,
      fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

end SubtypeTF.FieldDescTr_m457I

/-- Lifetimes of the children of a type (for the `down` / `peel` moves). -/
theorem Ty.lifetimes_child_m457I :
    (∀ {τ : Ty}, (Ty.box τ).lifetimes = τ.lifetimes) ∧
    (∀ {α : Option LftVar} {p c : Ty}, c.lifetimes ⊆ (Ty.mutBorrow α p c).lifetimes) ∧
    (∀ {α : Option LftVar} {c : Ty}, c.lifetimes ⊆ (Ty.mutLoan α c).lifetimes) ∧
    (∀ {α : Option LftVar} {c : Ty}, c.lifetimes ⊆ (Ty.shrLoan α c).lifetimes) := by
  refine ⟨fun {τ} => by simp only [Ty.lifetimes], fun {α p c} x hx => ?_, fun {α c} x hx => ?_,
    fun {α c} x hx => ?_⟩
  · simp only [Ty.lifetimes, Finset.mem_union]
    exact .inr hx
  · simp only [Ty.lifetimes, Finset.mem_union]
    exact .inr hx
  · simp only [Ty.lifetimes, Finset.mem_union]
    exact .inr hx

/-- Two list-membership facts for the `down` moves. -/
theorem Ty.lifetimes_tuple_m457I {τs : List Ty} {τ : Ty} (h : τ ∈ τs) :
    τ.lifetimes ⊆ (Ty.tuple τs).lifetimes := fun x hx => by
  simp only [Ty.lifetimes]
  exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, h, hx⟩)

theorem Ty.lifetimes_cons_m457I {T : String} {n : Nat} {τs υs : List Ty} {υ : Ty} (h : υ ∈ υs) :
    υ.lifetimes ⊆ (Ty.cons T n τs υs).lifetimes := fun x hx => by
  simp only [Ty.lifetimes]
  exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, h, hx⟩)

/-- **The congruent decomposition is tracked** (the Subtype-Refl case of DESC-TRACK, and any
    `LoanCongrFP`): its end node is a tracked target and its index is bounded. -/
theorem LoanCongrFP.track_m457I {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {σ τ u t : Ty} {P : PathElems} (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') :
    Ty.TgtAlong_m457I D τ P t ∧ LftSet.ArlBound Γ Α τ Α' := by
  induction h with
  | nil _ => exact ⟨.nil, .refl⟩
  | box _ ih =>
      exact ⟨.box ih.1, ih.2.lift_m457I .refl (by simp only [Ty.lifetimes]; exact fun _ h => h)⟩
  | mutBorrow _ _ _ _ ih =>
      exact ⟨.mutBorrow ih.1, ih.2.lift_m457I .filterLe_m457I Ty.lifetimes_child_m457I.2.1⟩
  | @tuple _ _ τs τs' i _ τ _ _ _ _ hget' _ _ _ ih =>
      refine ⟨.tuple hget' ih.1, ih.2.lift_m457I .refl fun x hx => ?_⟩
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget', hx⟩)
  | @cons _ _ T n τs τs' υs υs' k _ τ _ _ _ _ hget' _ _ _ _ _ _ ih =>
      refine ⟨.cons hget' ih.1, ih.2.lift_m457I .refl fun x hx => ?_⟩
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget', hx⟩)
  | mutLoan _ _ ih =>
      exact ⟨.mutLoan ih.1, ih.2.lift_m457I .refl Ty.lifetimes_child_m457I.2.2.1⟩
  | shrLoan _ _ ih =>
      refine ⟨.shrLoan ih.1, ih.2.lift_m457I ?_ Ty.lifetimes_child_m457I.2.2.2⟩
      simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan
  | ite0 _ _ ih =>
      refine ⟨.ite0 ih.1, ih.2.lift_m457I .refl fun x hx => ?_⟩
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ _ ih =>
      refine ⟨.ite1 ih.1, ih.2.lift_m457I .refl fun x hx => ?_⟩
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | variants _ _ _ hl' _ hk' _ _ ih =>
      exact ⟨.srcVariants (.inl ⟨_, _, _, rfl, hl', hk'⟩) ih.1,
        ih.2.lift_m457I .refl fun x hx => Ty.mem_lifetimes_variants.mpr
          ⟨_, Variants.lookup_mem hl', _, List.mem_of_getElem? hk', hx⟩⟩

/-- **The congruent decomposition bounds the source shared loans it crosses** (Subtype-SharedLoan:
    the source region below the target's, a lifetime of `τ`). -/
theorem LoanCongrFP.srcSL_m457I {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {σ τ u t : Ty} {P : PathElems} (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') :
    Ty.SrcSLB_m457I Γ Α τ σ P := by
  induction h with
  | nil _ => exact .nil
  | box _ ih =>
      exact .cons (fun _ _ he _ => by cases he) (fun h => by cases h with | box h => exact h) ih
        .refl (by simp only [Ty.lifetimes]; exact fun _ h => h)
  | mutBorrow _ _ _ _ ih =>
      exact .cons (fun _ _ he _ => by cases he) (fun h => by cases h with | mutBorrow h => exact h)
        ih .filterLe_m457I Ty.lifetimes_child_m457I.2.1
  | tuple hget hget' _ _ _ ih =>
      refine .cons (fun _ _ he _ => by cases he) (fun h => ?_) ih .refl
        (Ty.lifetimes_tuple_m457I (List.mem_of_getElem? hget'))
      cases h with
      | tuple hg h' =>
          rw [hget] at hg
          cases hg
          exact h'
  | cons hget hget' _ _ _ _ _ _ ih =>
      refine .cons (fun _ _ he _ => by cases he) (fun h => ?_) ih .refl
        (Ty.lifetimes_cons_m457I (List.mem_of_getElem? hget'))
      cases h with
      | cons hg h' =>
          rw [hget] at hg
          cases hg
          exact h'
  | mutLoan _ _ ih =>
      exact .cons (fun _ _ _ h => by cases h) (fun h => by cases h with | mutLoan h => exact h)
        ih .refl Ty.lifetimes_child_m457I.2.2.1
  | @shrLoan _ _ α β _ _ _ _ _ hle _ ih =>
      refine .cons (fun x σ₁ _ h => ?_) (fun h => by cases h with | shrLoan h => exact h) ih
        (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan)
        Ty.lifetimes_child_m457I.2.2.2
      simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨β, hle, .inr fun z hz => by subst hz; simp [Ty.lifetimes]⟩
  | ite0 _ _ ih =>
      refine .cons (fun _ _ he _ => by cases he) (fun h => by cases h with | ite0 h => exact h) ih
        .refl fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ _ ih =>
      refine .cons (fun _ _ he _ => by cases he) (fun h => by cases h with | ite1 h => exact h) ih
        .refl fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | variants _ _ hl hl' hσ hτ _ _ ih =>
      refine Ty.SrcSLB_m457I.consV (fun h => ?_) ih .refl fun x hx => Ty.mem_lifetimes_variants.mpr
        ⟨_, Variants.lookup_mem hl', _, List.mem_of_getElem? hτ, hx⟩
      cases h with
      | variants hl₀ hk₀ h' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hσ] at hk₀
          cases hk₀
          exact h'

/-- **DESC-TRACK** (m457I): the field descent of `BC.SubtypeTF.fieldDesc_fwv`, with the target
    node tracked along the descent's own path and the reached index bounded. Same induction (the
    source's size, then the target's); each case adds its target step and its index operation
    (`filterLe` at a mutable-borrow congruence, `insert` of the TARGET's region at a shared-loan
    congruence or Subtype-SharedLoan-Right, unchanged elsewhere). -/
theorem SubtypeTF.fieldDescTr_m457I {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) : ∀ (n m : Nat) {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      σ.size < n → τ.size < m → Ty.LoanAtFP σ P u → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ P u := by
  intro n
  induction n with
  | zero =>
      intro m Α σ τ P u hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ihn =>
  intro m
  induction m with
  | zero =>
      intro Α σ τ P u hn hm
      exact absurd hm (Nat.not_lt_zero _)
  | succ m ihm =>
  intro Α σ τ P u hn hm hσ hwf h
  have child : ∀ {Α₀ : LftSet} {σ₀ τ₀ : Ty} {P₀ : PathElems}, σ₀.size < σ.size →
      Ty.LoanAtFP σ₀ P₀ u → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ Α₀ σ₀ τ₀ →
      SubtypeTF.FieldDescTr_m457I D Δ Γ Α₀ σ₀ τ₀ P₀ u := fun {_ _ τ₀ _} hlt hσ₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hσ₀ hw₀ h₀
  cases P with
  | nil =>
      cases hσ.nil_inv
      refine .inl ⟨τ, Α, h, .refl, .nil, .refl, .nil, fun w σ' hr hw => ?_⟩
      cases hr
      exact hw
  | cons e P =>
  /- round m639A: a set of variants of the source, entered at a field of a present variant (as
     `SubtypeTF.coreDesc_m509B`) -/
  have vcase : ∀ {T τs V}, σ = .variants T τs V →
      ((∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
        ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
      SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ (e :: P) u := by
    intro T τs V hσv hstr
    subst hσv
    cases hσ with
    | @variants _ _ _ nv υs k σ₀ _ P' hl hk hσ' =>
        obtain ⟨τ₀, hc, hτ, hvs, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hk
        obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
        have hlt : σ₀.size < (Ty.variants T τs V).size := by
          have h₁ := Tys.size_lt_of_mem (List.mem_of_getElem? hk)
          have h₂ := Variants.size_lt_of_mem (Variants.lookup_mem hl)
          simp only [Ty.size]
          omega
        have hw₀ : σ₀.WellFormed D Δ := by
          rw [← e₀]
          exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
        exact (child hlt hσ' hw₀ hc).downV_m639 hτ (fun h' => .srcVariants hvs h')
          (Ty.VariantsFieldStep_m638.lifetimes_subset hvs) .refl
          (fun h' => by
            cases h' with
            | variants hl₀ hk₀ h'' =>
                rw [hl] at hl₀
                cases hl₀
                rw [hk] at hk₀
                cases hk₀
                exact h'')
          (fun h' => .variants hl hk h')
          (fun hr => by
            cases hr with
            | variants hl₀ hk₀ hr' =>
                rw [hl] at hl₀
                cases hl₀
                rw [hk] at hk₀
                cases hk₀
                exact ⟨_, hr', hreb _⟩)
  cases h with
  | variants h0 h1 => exact vcase h0 (.inl ⟨_, _, _, h1⟩)
  | variantsAdt h0 h1 => exact vcase h0 (.inr (.inl ⟨_, _, _, h1⟩))
  | variantsCons h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | variantsStruct h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := LoanCongrFP.refl_fwv hD (Γ := Γ) (Α := Α) hσ hwf
      obtain ⟨hT, hB⟩ := hcg.track_m457I
      exact .inl ⟨u, Α', hcg.leaf,
        ⟨fun _ hw' => hσ.wellFormed hw', fun _ hv => hσ.allValid hv⟩, hT, hB, hcg.srcSL_m457I,
        fun w σ' hr hw => hcg.replace hr hw⟩
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      have hw := Ty.WellFormed.ifThenElse_iff.mp hwf
      cases hσ with
      | ite0 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc₀).down .ite0 .ite0
            (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union]; exact .inl hx) .refl
            (fun _ _ he _ => by cases he) (fun h => by cases h with | ite0 h => exact h)
            .ite0 fun hr => ?_
          cases hr with
          | ite0 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc hc₁⟩
      | ite1 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.2 hc₁).down .ite1 .ite1
            (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx) .refl
            (fun _ _ he _ => by cases he) (fun h => by cases h with | ite1 h => exact h)
            .ite1 fun hr => ?_
          cases hr with
          | ite1 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc₀ hc⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      subst h0 h1
      cases hσ with
      | mutBorrow hσ' =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutBorrow .mutBorrow
            Ty.lifetimes_child_m457I.2.1 .filterLe_m457I (fun _ _ he _ => by cases he)
            (fun h => by cases h with | mutBorrow h => exact h) .mutBorrow fun hr => ?_
          cases hr with
          | mutBorrow hr' => exact ⟨_, hr', fun hc' => .mutBorrow rfl rfl hge hp hc' hwfp⟩
  | mutLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutLoan .mutLoan
            Ty.lifetimes_child_m457I.2.2.1 .refl (fun _ _ _ h => by cases h)
            (fun h => by cases h with | mutLoan h => exact h) .mutLoan fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoan rfl rfl hle hc'⟩
  | @shrLoan _ _ _ _ α β τ₂ τ₂' h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .shrLoan .shrLoan
            Ty.lifetimes_child_m457I.2.2.2
            (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan)
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr ⟨β, hle, .inr fun z hz => by subst hz; simp [Ty.lifetimes]⟩)
            (fun h => by cases h with | shrLoan h => exact h)
            .shrLoan fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoan rfl rfl hle hc'⟩
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      simp only [LftVar.monadLift_eq_ofOpt] at hsub hm ⊢
      have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      refine (ihm hn hlt hσ hwf hsub).peel .resLoan .peelRes (fun x hx => ?_) .refl
        fun h' => .resLoanRight (α := α) (β := β)
          (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
          (by simpa only [LftVar.monadLift_eq_ofOpt] using h') hw₁ hw₂
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inr hx
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      refine (ihm hn hlt hσ hwf hsub).peel .resBorrow .peelRB (fun x hx => ?_) .refl
        fun h' => .resBorrowRight rfl h' hwτ
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | @shrLoanSubsumed _ _ _ _ α β τ₂ τ₂' h0 h1 hβ hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr ⟨β, hle, .inl hβ⟩)
            (fun h => by cases h with | shrLoan h => exact h) .shrLoan fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanSubsumed rfl rfl hβ hle hc'⟩
  | box h0 h1 hc =>
      subst h0 h1
      cases hσ with
      | box hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ'
            (Ty.WellFormed.box_iff.mp hwf) hc).down .box .box
            (by simp only [Ty.lifetimes]; exact Finset.Subset.refl _) .refl
            (fun _ _ _ h => by cases h) (fun h => by cases h with | box h => exact h)
            .box fun hr => ?_
          cases hr with
          | box hr' => exact ⟨_, hr', fun hc' => .box rfl rfl hc'⟩
  | @tuple _ _ _ _ τs τs' h0 h1 hlen hall =>
      subst h0 h1
      cases hσ with
      | @tuple _ i σ₀ _ _ hget hσ' =>
          obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall i hi
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.tuple τs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' (Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget))
            hc).down (.tuple (List.getElem_mem _)) (.tuple (List.getElem?_eq_getElem _))
            (Ty.lifetimes_tuple_m457I (List.getElem_mem _)) .refl (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | tuple hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .tuple hget h) fun hr => ?_
          cases hr with
          | tuple hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .tuple rfl rfl (by simpa using hlen) fun j hj => ?_⟩
              have hj' : j < τs.length := by simpa using hj
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j hj'
  | @bot _ _ _ _ _ A h0 h1 hf hc hwA =>
      subst h0 h1
      exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil, .inl ⟨A, rfl, .bot rfl rfl hf hc hwA⟩, .refl,
        .nil, .refl, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | mutLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl (fun _ _ _ h => by cases h)
            (fun h => by cases h with | mutLoan h => exact h) .mutLoan fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hd hc'⟩
  | @shrLoanDeadLeft _ _ _ _ α τ₂ τ₂' h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inl hd)
            (fun h => by cases h with | shrLoan h => exact h) .shrLoan fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanDeadLeft rfl rfl hd hc'⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        exact (ihm hn hlt hσ hwf hsub).peel .mutLoan .peelMut Ty.lifetimes_child_m457I.2.2.1 .refl
          (.mutLoanRight rfl rfl)
      · exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil,
          .inr (.inl ⟨ρ, τ', rfl, hρ, hsub, hf⟩),
          by simpa only [LftVar.monadLift_eq_ofOpt] using SubtypeTF.DescTgt_m186B.refl,
          by simpa only [LftVar.monadLift_eq_ofOpt] using Ty.TgtAlong_m457I.nil, .refl, .nil,
          fun w σ' hr hw => by
            cases hr
            simpa only [LftVar.monadLift_eq_ofOpt] using hw⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .mutLoan .peelMut Ty.lifetimes_child_m457I.2.2.1 .refl
        (.mutLoanRight rfl rfl)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .shrLoan .peelShr Ty.lifetimes_child_m457I.2.2.2
        (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan)
        (.shrLoanRight rfl rfl)
  | @cons _ _ _ _ T n τs τs' υs υs' h0 h1 hlenτ hcomp hlenυ hall hwf' =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall k hk
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.cons T n τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hc).down (.cons (List.getElem_mem _))
            (.cons (List.getElem?_eq_getElem _)) (Ty.lifetimes_cons_m457I (List.getElem_mem _))
            .refl (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .cons rfl rfl hlenτ hcomp (by simpa using hlenυ)
                (fun j hj => ?_) hwf'⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consAdt _ _ _ _ T T_d n' αs' τs τs' υs τf hlenTV h0 h1 hd hl hlenτ hc hw hnc hex hf hlenυ hall =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          have hkf : k < τf.length := hlenυ ▸ hk
          have hF : (T_d.fieldTypes n' αs' τs')[k]? = some τf[k] := by
            subst hf
            exact List.getElem?_eq_getElem _
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down (by subst hf; exact .consAdt hd hlenTV _)
            (.consAdt hd hex hF) (Ty.ArlPathAt.fieldType_lifetimes_subset hF) .refl
            (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .consAdt hlenTV rfl rfl hd hl hlenτ hc hw hnc hex hf
                (by simpa using hlenυ) fun j hj => ?_⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consVariants _ _ _ _ T n' τs τs' υs υs' V' h0 h1 hcore hlk hlenυ hall =>
      /- merge m638: a constructor below a set of variants (Subtype-Cons-Variants), as
         `SubtypeTF.coreDesc_m509B` (round m638B) -/
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hk' : k < υs'.length := hlenυ ▸ hk
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          have hτ : SubtypeTF.DescTgt_m186B D Δ (.variants T τs' V') υs'[k] :=
            ⟨fun _ hw => (Ty.WellFormed.variants_inv hw).2 n' υs' hlk k hk',
              fun _ hv => Ty.ValidLifetimes_variants.mp hv υs' (Variants.lookup_mem hlk) _
                (List.getElem_mem hk')⟩
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down hτ
            (fun h => .variants hlk (List.getElem?_eq_getElem _) h)
            (fun x hx => Ty.mem_lifetimes_variants.mpr
              ⟨_, Variants.lookup_mem hlk, _, List.getElem_mem hk', hx⟩) .refl
            (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | @cons _ _ _ _ _ _ σ₀' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => ?_⟩
              have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
                  SubtypeTF D Δ Γ Α (υs.set k σ₀')[j] υs'[j] := by
                intro j hj hj'
                have hj₀ : j < υs.length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hc'
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj₀
              have hlen' : (υs.set k σ₀').length = υs'.length := by simpa using hlenυ
              exact .consVariants rfl rfl
                (Subtype.cons_variants_fields hD hcore hwf hlk hlen'
                  fun j hj hj' => (hfld j hj hj').toSubtype)
                hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj)
  | mutBorrowDeadRight h1 hd hf _ hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩),
        .refl, .nil, .refl, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | shrBorrowDeadRight h1 hd hf hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩),
        .refl, .nil, .refl, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | _ =>
      subst_vars
      cases hσ

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **DESC-TRACK at a folded field** (m457I; `Value.fieldDesc_of_wf_fwv` with tracking). -/
theorem Value.fieldDescTr_of_wf_m457I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {R : PathElems} {R' : BC.PathElems} {u : Value} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    (hk : k < vs.length) (hsR : vs[k].SLPathFP R R') (hru : Read vs[k] R u) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.FieldDescTr_m457I D Δ.toBC Γh Α vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' u.toBC := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  exact ⟨T_d, hT, hk', BC.SubtypeTF.fieldDescTr_m457I hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hsR.read_toBC hru) hfwf ((hty trivial k hk hk').toTransFree hD hfwf)⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA

/-! ### VIS-NO-HBV -/

/-- Proof-only (m457I): **HID-BELOW-VIEW on the TRACKED reached outcome** — `Env.HidBelowView_m413B`
    with the image node tracked along the descent's path (`BC.Ty.TgtAlong_m457I`) and the index
    bounded (`BC.LftSet.ArlBound`). The untracked form has `Α'` existential with only the rebuild to
    constrain it, so no lifetime bound can be read off it. -/
def Env.HidBelowViewTr_m457I (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γh : BC.LftCtx)
    (Hd : Lifetime → Prop) (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) (u : BC.Ty)
    (a : Lifetime) : Prop :=
  ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γh Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    BC.Ty.TgtAlong_m457I D τ P (.mutBorrow β τ'_p τ'_c) ∧ BC.LftSet.ArlBound Γh Α τ Α' ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γh Α' w (.mutBorrow β τ'_p τ'_c) → BC.SubtypeTF D Δ Γh Α σ' τ) ∧
    ∃ γ, Hd γ ∧ BC.LftLe Γh (some γ) (some a) ∧ (β = some γ ∨ ∃ b ∈ Α', BC.LftLe Γh (some γ) b)

/-- The tracked form implies the tree's form. -/
theorem Env.HidBelowViewTr_m457I.toHBV {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    {a : Lifetime} (h : Env.HidBelowViewTr_m457I D Δ Γh Hd Α σ τ P u a) :
    Env.HidBelowView_m413B D Δ Γh Hd Α σ τ P u a := by
  obtain ⟨β, p, c, Β, hs, ht, -, -, hr, hγ⟩ := h
  exact ⟨β, p, c, Β, hs, ht, hr, hγ⟩

/-- **VIS-NO-HBV, the core** (m457I): HID-BELOW-VIEW on the tracked outcome is impossible as soon as
    no hidden `γ ≤ a` is below a member of the START index `Α`, below a lifetime of the field type
    `τ`, or below `∅`. (Region case: the image region is a lifetime of `τ` by the tracked path; index
    case: every reached member is below a start member or a lifetime of `τ` by `ArlBound`.) -/
theorem Env.visNoHbv_core_m457I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    {a : Lifetime}
    (hA : ∀ μ ∈ Α, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ)
    (hτ : ∀ l ∈ τ.lifetimes, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) →
      ¬ BC.LftLe Γh (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ BC.LftLe Γh (some γ) none) :
    ¬ Env.HidBelowViewTr_m457I D Δ Γh Hd Α σ τ P u a := by
  rintro ⟨β, p, c, Β, -, -, hT, hB, -, γ, hγ, hγa, hβ | ⟨b, hb, hγb⟩⟩
  · subst hβ
    have hmem : γ ∈ (BC.Ty.mutBorrow (some γ : Option Lifetime) p c).lifetimes := by
      simp [BC.Ty.lifetimes]
    exact hτ γ (hT.lifetimes_subset hmem) γ hγ hγa .refl
  · obtain ⟨δ, hbδ, hδ⟩ := hB b hb
    have hγδ := BC.LftLe.trans hγb hbδ
    rcases hδ with hδ | hδ
    · exact hA δ hδ γ hγ hγa hγδ
    · cases δ with
      | none => exact hnone γ hγ hγδ
      | some z => exact hτ z (hδ z rfl) γ hγ hγa hγδ

/-- The BC view along a visible path names only lifetimes of the root's BC view. -/
theorem Value.toBC_lifetimes_visibleAlong_m457I :
    ∀ (Q : PathElems) {v w : Value}, v.VisibleAlong Q → Read v Q w →
      w.toBC.lifetimes ⊆ v.toBC.lifetimes
  | [], v, w, _, hr => by
      cases Read.det hr (.base rfl rfl)
      exact Finset.Subset.refl _
  | e :: Q, v, w, hv, hr => by
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_of_visibleChildAt hc] at hc'
      cases hc'
      exact (Value.toBC_lifetimes_visibleAlong_m457I Q hcQ hr').trans
        (Value.toBC_lifetimes_visibleChildAt hc)

/-- **VIS-NO-HBV at a VISIBLE fold** (m457I, the End exit's instance, `Hd = (· ∈ Ω.hidden)`): `K`
    read at the visible path `Q` of a named binding, its field type `τ` (existentials at `ηs`), the
    descent started at the visible index `alphaAt ∅ root Q`. Owed (stated as `hηs`, [A] in the
    report): a hidden `γ ≤ a` is below no existential of `K` (K unanchored: only `η` itself is
    below `η`, and `η ≤ a` contradicts pinnability, `Env.existential_not_le_view_m420A`). -/
theorem Env.visNoHbv_fold_m457I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {x : String} {root : Value}
    (hbind : (BC.Binder.named x, root) ∈ Ω.bindings) {Q : PathElems} (hvis : root.VisibleAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {T_d : BC.TypeDecl}
    {k : Nat} {τ : BC.Ty} (hf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ)
    {a : Lifetime}
    (hηs : ∀ η ∈ ηs, ∀ γ ∈ Ω.hidden, BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) →
      ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) (some η))
    {σ : BC.Ty} {P : BC.PathElems} {u : BC.Ty} :
    ¬ Env.HidBelowViewTr_m457I D Δ (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ τ P u a := by
  -- the good predicate: no hidden `γ ≤ a` below `μ`
  have hnone : ∀ γ, γ ∈ Ω.hidden → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) none := fun γ hγ hle =>
    BC.LftLiveOpt.not_le_none (by
      show γ ∈ (Env.hctx Γ Ω).live
      exact (Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)) hle
  have hA : ∀ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, ∀ γ, γ ∈ Ω.hidden →
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ := by
    refine Value.alphaAt_good_visible_m420A
      (G := fun μ => ∀ γ, γ ∈ Ω.hidden → BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) →
        ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ)
      (fun x b hxb hb γ hγ hγa hγx => hb γ hγ hγa (hγx.trans hxb))
      (fun γ hγ _ hle => hnone γ hγ hle) Q hvis
      (fun y hy γ hγ _ hle => Env.hidLe_notNamed_m420A hhw hup hbind hγ hy hle)
      (fun μ hμ => absurd hμ (Finset.notMem_empty μ))
  have hKl : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ⊆ root.toBC.lifetimes := by
    have := Value.toBC_lifetimes_visibleAlong_m457I Q hvis hrK
    rwa [Value.toBC_adt_folded_m460A] at this
  refine Env.visNoHbv_core_m457I hA (fun l hl γ hγ hγa hle => ?_) hnone
  rcases Finset.mem_union.mp (FoldExLink.fieldTypesExists_lifetimes_subset (T := T) hf hl) with
    hl | hl
  · exact Env.hidLe_notNamed_m420A hhw hup hbind hγ (hKl hl) hle
  · exact hηs l (List.mem_toFinset.mp hl) γ hγ hγa hle

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA

/-- **Below an existential of an unanchored fold only the existential itself** (m457I): a hidden
    `γ ≤ η` in `Γ^Ω`, `η` hidden by a fold with no anchor, is `η` (`Env.hctx_lftLe_hidden_up`: else
    the last anchor-chain step ends at `η`, `Env.unanchored_no_anchor`). -/
theorem Env.hidLe_existential_m457I {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {b : BC.Binder} {root : Value} (hget : Ω.bindings[i]? = some (b, root))
    {Q : PathElems} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n cons hdr τs vs ηs none φ)) {η : Lifetime} (hη : η ∈ ηs)
    {γ : Lifetime} (hγ : γ ∈ Ω.hidden) (hle : BC.LftLe (Env.hctx Γ Ω) (some γ) (some η)) :
    γ = η := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hf : (ηs, (none : Option Lifetime)) ∈ Ω.folds :=
    EnvRead.mem_folds_m460A (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hηh : η ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨(ηs, none), hf, hη⟩
  have hno_in : ∀ a, (⟨a, η⟩ : BC.LftConstraint) ∉ (Env.hctx Γ Ω).constraints := by
    intro a hc
    rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hpa, -⟩ | ⟨-, -, hll, -⟩
    · exact hhw.not_live η hηh (Γ.liveValid _ hc).2
    · exact Env.unanchored_no_anchor_m460A hhw hf hη a hpa
    · exact hhw.not_live η hηh hll
  have hstep : ∀ {u w : Option Lifetime}, BC.LftLe (Env.hctx Γ Ω) u w →
      w = some η → ¬ BC.LftDead (Env.hctx Γ Ω) u → u = some η := by
    intro u w h
    induction h with
    | refl heq => intro hw _; exact heq.trans hw
    | @assum a b hc =>
        intro hw _
        cases hw
        exact absurd hc (hno_in a)
    | @trans u m w h₁ h₂ ih₁ ih₂ =>
        intro hw hnd
        have hm : ¬ BC.LftDead (Env.hctx Γ Ω) m := fun hd => hnd (BC.LftDead.leDead hd h₁)
        exact ih₁ (ih₂ hw hm) hnd
    | deadLe hd => intro _ hnd; exact absurd hd hnd
  exact Option.some.inj (hstep hle rfl (Env.hctx_not_dead_of_hidden hγ))

/-- **The existential clause of VIS-NO-HBV** (m457I): on a pinnable path through an unanchored
    fold `K`, no hidden `γ ≤ a ≤ α₀` is below an existential of `K`. -/
theorem Env.existential_noHbv_m457I {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {a α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hnpα₀ : α₀ ∉ Env.prot Γ Ω)
    (haα₀ : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) {i : Nat}
    {b : BC.Binder} {root : Value} (hget : Ω.bindings[i]? = some (b, root)) {P : PathElems}
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P) {Q₁ S : PathElems}
    {e : PathElem} (hP : P = Q₁ ++ e :: S) {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q₁ (.adt T n false hdr τs vs ηs none φ)) :
    ∀ η ∈ ηs, ∀ γ ∈ Ω.hidden, BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) →
      ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) (some η) := by
  intro η hη γ hγ hγa hγη
  cases Env.hidLe_existential_m457I hhw hget hrK hη hγ hγη
  exact Env.existential_not_le_view_m420A hhw hα₀ hnpα₀ haα₀ hget hpin hP hrK hη hγa

/-- **VIS-NO-HBV at the exit residue's visible fold** (m457I; all clauses discharged): `K` read at
    the VISIBLE path `Q` of a named binding on a pinnable path `P = Q ++ e :: S`, no anchor, its
    field type `τ`; the view `a ≤ α₀`. No tracked HID-BELOW-VIEW. -/
theorem Env.visNoHbv_m457I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {P Q S : PathElems} {e : PathElem}
    (hP : P = Q ++ e :: S) {α₀ a : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hnpα₀ : α₀ ∉ Env.prot Γ Ω)
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P)
    (haα₀ : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) (hvis : root.VisibleAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) {T_d : BC.TypeDecl}
    {k : Nat} {τ : BC.Ty} (hf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ)
    {σ : BC.Ty} {P' : BC.PathElems} {u : BC.Ty} :
    ¬ Env.HidBelowViewTr_m457I D Δ (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ τ P' u a :=
  Env.visNoHbv_fold_m457I hhw hup (List.mem_of_getElem? hget) hvis hrK hf
    (Env.existential_noHbv_m457I hhw hα₀ hnpα₀ haα₀ hget hpin hP hrK)

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

/-- A tracked target path continued at its end node by target peels / steps on the empty path
    (the tracked twin of `reachedMB_m413B`'s undoing of the target peels at `M`). -/
theorem Ty.TgtAlong_m457I.append_nil {D : DeclCtx} {τ t t' : Ty} {P : PathElems}
    (h : Ty.TgtAlong_m457I D τ P t) (h' : Ty.TgtAlong_m457I D t [] t') :
    Ty.TgtAlong_m457I D τ P t' := by
  induction h with
  | nil => exact h'
  | box _ ih => exact .box (ih h')
  | tuple hget _ ih => exact .tuple hget (ih h')
  | cons hget _ ih => exact .cons hget (ih h')
  | mutBorrow _ ih => exact .mutBorrow (ih h')
  | mutLoan _ ih => exact .mutLoan (ih h')
  | shrLoan _ ih => exact .shrLoan (ih h')
  | ite0 _ ih => exact .ite0 (ih h')
  | ite1 _ ih => exact .ite1 (ih h')
  | srcLoan _ ih => exact .srcLoan (ih h')
  | peelMut _ ih => exact .peelMut (ih h')
  | peelShr _ ih => exact .peelShr (ih h')
  | peelRes _ ih => exact .peelRes (ih h')
  | peelRB _ ih => exact .peelRB (ih h')
  | consAdt hd hex hF _ ih => exact .consAdt hd hex hF (ih h')
  | variants hl hk _ ih => exact .variants hl hk (ih h')
  | srcVariants hst _ ih => exact .srcVariants hst (ih h')

/-- The structural image (`Ty.StructAt`) is a tracked image. -/
theorem Ty.TgtAlong_m457I.of_structAt {D : DeclCtx} {τ t : Ty} {P : PathElems}
    (h : Ty.StructAt τ P t) : Ty.TgtAlong_m457I D τ P t :=
  Ty.TgtAlong_m457I.of_arlPathAt (Ty.ArlPathAt.of_structAt h)

/-- A shared-loan target peel at the end keeps the bound (its region is a lifetime of `τ`). -/
theorem LftSet.ArlBound.insert_of_mem_m457I {Γ : LftCtx} {Α Α' : LftSet} {τ : Ty}
    (h : LftSet.ArlBound Γ Α τ Α') {ρ : Option Lifetime}
    (hρ : ∀ z, ρ = some z → z ∈ τ.lifetimes) : LftSet.ArlBound Γ Α τ (insert ρ Α') := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨b, .refl, .inr hρ⟩
  · exact h b hb

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-! ### The generalized chain over loan-spine paths (exit and pass) -/

/-- Proof-only (m457I): **the NRAISE-B chain over loan-spine paths** — `Env.ExitChainFPB_m446B`
    with every structural path `StructAlong R` / `StructAt τ (toBCS R) t` replaced by an `SLPathFP`
    path `R ↦ R'` (structural heads, fake mutable loans, visible and hidden shared loans, `ite`)
    and a TRACKED image `BC.Ty.TgtAlong_m457I D τ R' t` (loan congruences, source loan peels,
    target loan / reservation peels, Subtype-Cons-Adt):
    * `leaf`: `M` at the loan-spine path `Q`, imaged at a mutable-borrow type;
    * `step`: an unanchored fold `K` at the loan-spine path `R`, imaged at `K'` (its ADT, header
      `(αs', θ)`, any type arguments: NRAISE-B), and `K`'s field `k` a chain against `K'`'s field
      type;
    * `botLeaf`: a node `c₀` at the loan-spine path `R` crossing no mutable borrow strictly and
      without hard initial lifetime, imaged at `⊥ A` (terminal fold-field WRAP; rest arbitrary).
    One inductive for the exit AND the pass (the pass reads `botLeaf` as its fold-field WRAP). -/
inductive Env.ExitChainFPL_m457I (D : BC.DeclCtx) : Value → BC.Ty → PathElems → Prop
  | leaf {f : Value} {τ : BC.Ty} {Q : PathElems} {Q' : BC.PathElems} {β : Option Lifetime}
      {τ'_p τ'_c : BC.Ty}
      (hQ : f.SLPathFP Q Q') (hτ : BC.Ty.TgtAlong_m457I D τ Q' (.mutBorrow β τ'_p τ'_c)) :
      Env.ExitChainFPL_m457I D f τ Q
  | step {f : Value} {τ : BC.Ty} {R S : PathElems} {R' : BC.PathElems} {k : Nat} {T : String}
      {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f' : Value} {T_d : BC.TypeDecl}
      (hR : f.SLPathFP R R')
      (hK : Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
      (hτ : BC.Ty.TgtAlong_m457I D τ R'
        (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC)
      (hf' : vs[k]? = some f') (hT : D.HasTypeDecl T T_d)
      (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length)
      (hnext : Env.ExitChainFPL_m457I D f' (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] S) :
      Env.ExitChainFPL_m457I D f τ (R ++ .field k :: S)
  | botLeaf {f : Value} {τ : BC.Ty} {R P : PathElems} {R' : BC.PathElems} {c₀ : Value}
      {A : BC.Ty}
      (hR : f.SLPathFP R R')
      (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
        ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read f R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
      (hrc : Read f R c₀) (hhi : c₀.hardInitLfts = ∅)
      (hτ : BC.Ty.TgtAlong_m457I D τ R' (.bot A)) :
      Env.ExitChainFPL_m457I D f τ (R ++ P)

/-- The structural NRAISE-B chain is a loan-spine chain (m457I): every existing producer survives. -/
theorem Env.ExitChainFPB_m446B.toL_m457I {D : BC.DeclCtx} {f : Value} {τ : BC.Ty}
    {S : PathElems} (h : Env.ExitChainFPB_m446B D f τ S) : Env.ExitChainFPL_m457I D f τ S := by
  induction h with
  | leaf hQ hτ => exact .leaf hQ.slPathFP_m420A (.of_structAt hτ)
  | step hR hK hτ hf' hT hk _ ih => exact .step hR.slPathFP_m420A hK (.of_structAt hτ) hf' hT hk ih
  | botLeaf hR hnc hrc hhi hτ => exact .botLeaf hR.slPathFP_m420A hnc hrc hhi (.of_structAt hτ)

/-- Proof-only (m457I): **the loan-spine chain shape** — `Env.ExitChainShapeB_m446B` with
    `Env.ExitChainFPL_m457I` (a VISIBLE fold `K₀` on `M`'s path, then the chain). -/
def Env.ExitChainShapeL_m457I (D : BC.DeclCtx) (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ S : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime)
    (ζ₀ : Option Lifetime) (φ₀ : Bool) (f₀ : Value) (T_d₀ : BC.TypeDecl)
    (hk₀ : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
    π.projs = Q₀ ++ .field k₀ :: S ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ ζ₀ φ₀) ∧ root.VisibleAlong Q₀ ∧
    vs₀[k₀]? = some f₀ ∧ D.HasTypeDecl T₀ T_d₀ ∧
    Env.ExitChainFPL_m457I D f₀ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] S

theorem Env.ExitChainShapeB_m446B.toL_m457I {D : BC.DeclCtx} {root : Value} {π : Path}
    (h : Env.ExitChainShapeB_m446B D root π) : Env.ExitChainShapeL_m457I D root π := by
  obtain ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀, hπ, hK₀, hv, hf, hT,
    hch⟩ := h
  exact ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀, hπ, hK₀, hv, hf, hT,
    hch.toL_m457I⟩

/-- Proof-only (m457I): **the residue's `hrn` restated on the TRACKED reached outcome** — every
    tracked reached outcome of the (SL) descent at `M` (target `t` along `Q'`, index `Α'` bounded by
    the fold's index and the field type) is tracked HID-BELOW-VIEW outside the loan-spine chain shape,
    or the E4 shape (kept verbatim from the residue, abstracted as `E4`). -/
def Env.ReachedNormTr_m457I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems)
    (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (E4 : Prop) : Prop :=
  ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (Q' : BC.PathElems) (T_d : BC.TypeDecl),
    hdr = some (αs, θ₀) → c.SLPathFP P' Q' → D.HasTypeDecl T T_d →
    ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (t : BC.Ty)
      (Α' : BC.LftSet),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC t →
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t →
      BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' t →
      BC.LftSet.ArlBound (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α' →
      (∀ w' σ', BC.Ty.LoanReplaceFP c.toBC Q'
          (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC w' σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
      (Env.HidBelowViewTr_m457I D Δ.toBC (Env.hctx Γ Ω) (· ∈ Ω.hidden)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
          (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC α ∧
          ¬ Env.ExitChainShapeL_m457I D root π) ∨ E4

/-- **At a VISIBLE fold the restated `hrn` leaves only E4** (m457I): the HID-BELOW-VIEW disjunct is
    refuted by VIS-NO-HBV for every tracked outcome (here: one given tracked outcome `hcaseTr`
    whose image is a mutable-borrow type is fed to `hrn`; the HBV disjunct is impossible). -/
theorem Env.reachedNormTr_visible_m457I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {π : Path} {Q P₁ S : PathElems}
    {e : PathElem} (hP : P₁ = Q ++ e :: S) {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden)
    (hnpα₀ : α₀ ∉ Env.prot Γ Ω)
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P₁) {α : Lifetime}
    (hαα₀ : BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀)) (hvis : root.VisibleAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) {k : Nat} {c : Value}
    {P' : PathElems} {ℓ : LoanId} {τ_p_0 τ_p : BC.Ty} {w : Value} {E4 : Prop}
    {Q' : BC.PathElems} {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hrn : Env.ReachedNormTr_m457I D Δ Γ Ω π root Q T n (some (αs, θ₀)) τs ηs k c P' ℓ α₀ α
      τ_p_0 τ_p w E4)
    (hsl : c.SLPathFP P' Q') {t : BC.Ty} {Α' : BC.LftSet}
    (hs : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC t)
    (ht : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t)
    (hT' : BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' t)
    (hB : BC.LftSet.ArlBound (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α')
    (hr : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC Q'
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    E4 := by
  rcases hrn αs θ₀ Q' T_d rfl hsl hT hk' t Α' hs ht hT' hB hr with ⟨hhbv, -⟩ | h4
  · exact absurd hhbv (Env.visNoHbv_m457I hhw hup hget hP hα₀ hnpα₀ hpin hαα₀ hvis hrK
      (List.getElem?_eq_getElem hk'))
  · exact h4

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA

/-! ### INDEX-GOOD across loan spines: the LLBCα index along the descended path -/

private theorem Value.SLPathFP.splitV_nil_m457I {c : Value} {R₂ : PathElems} {R' : BC.PathElems}
    (h : c.SLPathFP R₂ R') :
    ∃ R₁' R₂', R' = R₁' ++ R₂' ∧ c.SLPathFP [] R₁' ∧ ∀ N, Read c [] N → N.SLPathFP R₂ R₂' :=
  ⟨[], R', rfl, .nil, fun N hN => by
    cases Read.det hN (.base rfl rfl)
    exact h⟩

/-- **A split of the VALUE path of a path through loans is a split of its BC image** (the converse
    direction of `Value.SLPathFP.split_fwv`). -/
theorem Value.SLPathFP.splitV_m457I {c : Value} {R : PathElems} {R' : BC.PathElems}
    (h : c.SLPathFP R R') : ∀ {R₁ R₂ : PathElems}, R = R₁ ++ R₂ →
      ∃ R₁' R₂', R' = R₁' ++ R₂' ∧ c.SLPathFP R₁ R₁' ∧ ∀ N, Read c R₁ N → N.SLPathFP R₂ R₂' := by
  induction h with
  | nil =>
      intro R₁ R₂ hR
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hR.symm
      exact Value.SLPathFP.splitV_nil_m457I .nil
  | @box v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.box h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.deref :: R₁', R₂', rfl, .box hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.mutBorrow h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.deref :: R₁', R₂', rfl, .mutBorrow hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @tuple vs i v P P' hget h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.tuple hget h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field i :: R₁', R₂', rfl, .tuple hget hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.adt hget h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field i :: R₁', R₂', rfl, .adt hget hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @variants T n τs vs V i v P P' hn hget h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.variants hn hget h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field n :: .field i :: R₁', R₂', rfl, .variants hn hget hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @fakeMutLoan α v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.fakeMutLoan h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.loan :: R₁', R₂', rfl, .fakeMutLoan hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @shrLoanVis ℓ α v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.shrLoanVis h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.loan :: R₁', R₂', rfl, .shrLoanVis hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @shrLoanHid ℓ α v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.shrLoanHid h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨R₁', R₂', rfl, .shrLoanHid hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @iteT sy v τ_i_0 τ P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.iteT h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field 0 :: R₁', R₂', rfl, .iteT hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @iteF sy v τ_i_0 τ P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m457I (.iteF h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field 1 :: R₁', R₂', rfl, .iteF hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr

/-- **The visible shared loans crossed on the value path are the source shared loans crossed on its
    BC image** (m457I): `BC.Ty.SrcSLB_m457I` of the field descent bounds their lifetimes. -/
theorem Value.SLPathFP.slb_m457I {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Ty} {c : Value}
    {R : PathElems} {R' : BC.PathElems} (h : c.SLPathFP R R')
    (hS : BC.Ty.SrcSLB_m457I Γ Α τ c.toBC R') :
    ∀ R₁ R₂ ℓ α v, R = R₁ ++ .loan :: R₂ → Read c R₁ (.shrLoan true ℓ α v) →
      BC.LftSet.SLB_m457I Γ Α τ α := by
  intro R₁ R₂ ℓ α v hR hr
  obtain ⟨R₁', R₂', rfl, hs₁, hrest⟩ := h.splitV_m457I hR
  have h₂ := hrest _ hr
  cases h₂ with
  | shrLoanVis h₂' =>
      have hat := hs₁.read_toBC hr
      simp only [Value.toBC] at hat
      exact hS R₁' _ α v.toBC rfl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hat)

/-- **INDEX-GOOD along a loan-spine path** (m457I): the LLBCα index `Value.alphaAt` along an
    `SLPathFP` path stays good when the start index is good and every VISIBLE shared loan crossed has
    a good lifetime (it only filters at borrows and inserts visible shared-loan lifetimes). -/
theorem Value.alphaAt_good_slPath_m457I {Θ : BC.LftCtx} {G : Option Lifetime → Prop}
    (hG : ∀ x b, BC.LftLe Θ x b → G b → G x) {c : Value} {R : PathElems} {R' : BC.PathElems}
    (h : c.SLPathFP R R') :
    ∀ {Α : BC.LftSet}, (∀ μ ∈ Α, G μ) →
      (∀ R₁ R₂ ℓ α v, R = R₁ ++ .loan :: R₂ → Read c R₁ (.shrLoan true ℓ α v) → G α) →
      ∀ μ ∈ Value.alphaAt Θ Α c R, G μ := by
  induction h with
  | nil => exact fun hA _ => by simpa only [Value.alphaAt] using hA
  | box _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt] using ih hA fun R₁ R₂ ℓ α v hR hr =>
        hsl (.deref :: R₁) R₂ ℓ α v (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | mutBorrow _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt] using ih (BC.LftSet.filterLe_good_m420A hG hA)
        fun R₁ R₂ ℓ α v hR hr =>
          hsl (.deref :: R₁) R₂ ℓ α v (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | tuple hget _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt, hget] using ih hA fun R₁ R₂ ℓ α v hR hr =>
        hsl (.field _ :: R₁) R₂ ℓ α v (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp only [Value.childAt, hget], hr⟩)
  | adt hget _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt, hget] using ih hA fun R₁ R₂ ℓ α v hR hr =>
        hsl (.field _ :: R₁) R₂ ℓ α v (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp only [Value.childAt, hget], hr⟩)
  | variants _ hget _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt, hget] using ih hA fun R₁ R₂ ℓ α v hR hr =>
        hsl (.field _ :: R₁) R₂ ℓ α v (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp only [Value.childAt, hget], hr⟩)
  | fakeMutLoan _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt] using ih hA fun R₁ R₂ ℓ α v hR hr =>
        hsl (.loan :: R₁) R₂ ℓ α v (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | @shrLoanVis ℓ₀ α₀ v₀ P P' _ ih =>
      intro Α hA hsl
      have hα₀ : G α₀ := hsl [] P ℓ₀ α₀ v₀ rfl (.base rfl rfl)
      simp only [Value.alphaAt, if_true]
      refine ih (fun μ hμ => ?_) fun R₁ R₂ ℓ α v hR hr =>
        hsl (.loan :: R₁) R₂ ℓ α v (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
      rcases Finset.mem_insert.mp hμ with rfl | hμ
      · exact hα₀
      · exact hA μ hμ
  | shrLoanHid _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt, Bool.false_eq_true, if_false] using ih hA
        fun R₁ R₂ ℓ α v hR hr =>
          hsl (.loan :: R₁) R₂ ℓ α v (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | iteT _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt] using ih hA fun R₁ R₂ ℓ α v hR hr =>
        hsl (.ifThenElse :: R₁) R₂ ℓ α v (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | iteF _ ih =>
      intro Α hA hsl
      simpa only [Value.alphaAt] using ih hA fun R₁ R₂ ℓ α v hR hr =>
        hsl (.ifThenElse :: R₁) R₂ ℓ α v (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)

/-- **INDEX-GOOD at a nested node below a VISIBLE fold** (m457I; the chain's `hGI` over loan spines):
    the descent of `K₀`'s field (visible `K₀`, tracked, `SrcSLB`) to a node at the `SLPathFP` path
    `R` makes the LLBCα index there (`alphaAt` from `K₀`'s index along `R`) free of members above a
    hidden `γ ≤ a`: the start index and the field type's lifetimes are good (VIS-NO-HBV's facts) and
    a dead shared-loan lifetime is below no live `γ`. -/
theorem Env.alphaAt_good_nested_m457I {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {P Q S : PathElems} {e : PathElem}
    (hP : P = Q ++ e :: S) {α₀ a : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hnpα₀ : α₀ ∉ Env.prot Γ Ω)
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P)
    (haα₀ : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) (hvis : root.VisibleAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) {T_d : BC.TypeDecl}
    {k : Nat} {τ : BC.Ty} (hf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ)
    {c : Value} {R : PathElems} {R' : BC.PathElems} (hsl : c.SLPathFP R R')
    (hS : BC.Ty.SrcSLB_m457I (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) τ c.toBC R') :
    ∀ μ ∈ Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R,
      ∀ γ ∈ Ω.hidden, BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) →
        ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ := by
  set G : Option Lifetime → Prop := fun μ => ∀ γ ∈ Ω.hidden,
    BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ with hGdef
  have hGd : ∀ x b, BC.LftLe (Env.hctx Γ Ω) x b → G b → G x := fun x b hxb hb γ hγ hγa hγx =>
    hb γ hγ hγa (hγx.trans hxb)
  have hnone : ∀ γ, γ ∈ Ω.hidden → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) none := fun γ hγ hle =>
    BC.LftLiveOpt.not_le_none (by
      show γ ∈ (Env.hctx Γ Ω).live
      exact (Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)) hle
  have hbind : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hA : ∀ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, G μ :=
    Value.alphaAt_good_visible_m420A hGd (fun γ hγ _ hle => hnone γ hγ hle) Q hvis
      (fun y hy γ hγ _ hle => Env.hidLe_notNamed_m420A hhw hup hbind hγ hy hle)
      (fun μ hμ => absurd hμ (Finset.notMem_empty μ))
  have hKl : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ⊆ root.toBC.lifetimes := by
    have := Value.toBC_lifetimes_visibleAlong_m457I Q hvis hrK
    rwa [Value.toBC_adt_folded_m460A] at this
  have hηs := Env.existential_noHbv_m457I hhw hα₀ hnpα₀ haα₀ hget hpin hP hrK
  have hτ : ∀ l ∈ τ.lifetimes, G (some l) := fun l hl γ hγ hγa hle => by
    rcases Finset.mem_union.mp (FoldExLink.fieldTypesExists_lifetimes_subset (T := T) hf hl) with
      hl | hl
    · exact Env.hidLe_notNamed_m420A hhw hup hbind hγ (hKl hl) hle
    · exact hηs l (List.mem_toFinset.mp hl) γ hγ hγa hle
  refine Value.alphaAt_good_slPath_m457I hGd hsl hA fun R₁ R₂ ℓ α v hR hr => ?_
  rcases hsl.slb_m457I hS R₁ R₂ ℓ α v hR hr with hd | ⟨y, hxy, hy | hy⟩
  · intro γ hγ _ hle
    have hlive : BC.LftLiveOpt (Env.hctx Γ Ω) (some γ) :=
      (Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)
    obtain ⟨z, hz, hzl⟩ := BC.LftLiveOpt.iff_exists.mp (BC.LftLiveOpt.of_le hlive hle)
    rcases hd with ⟨hz', hn⟩ | hn
    · cases hz.symm.trans hz'
      exact hn hzl
    · cases hz.symm.trans hn
  · exact hGd _ _ hxy (hA y hy)
  · cases y with
    | none => exact hGd _ _ hxy fun γ hγ _ hle => hnone γ hγ hle
    | some z => exact hGd _ _ hxy (hτ z (hy z rfl))

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### The tracked reached outcome at a mutable borrow (round m460A, R4b) -/

/-- Proof-only (round m460A): **the tracked normal forms of a reached outcome at a mutable-borrow
    source** — `BC.SubtypeTF.ReachedMB_m413B` whose mutable-borrow outcome keeps the TRACKING of
    the descent: the image `&β mut (τ'_p | τ'_c)` is a tracked target of `τ` along `P`
    (`BC.Ty.TgtAlong_m457I`, the undone target peels appended at the end) and the index reached
    there is bounded by the start index `Α` and `τ`'s lifetimes (`BC.LftSet.ArlBound`; a
    SharedLoan-Right peel inserts a region of the target, a lifetime of `τ`). -/
def BC.SubtypeTF.ReachedMBTr_m460A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) (u : BC.Ty) : Prop :=
  (∃ (A : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ Γ Α' u (.bot A) ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w (.bot A) →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (ρ : Option Lifetime) (τ' : BC.Ty) (Α' : BC.LftSet), ¬ BC.LftDead Γ ρ ∧
    BC.SubtypeTF D Δ (Γ.killOpt ρ) Α' u τ' ∧ BC.Forgettable D Δ Γ Α' true u ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γ Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w t →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∧
    ((∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧ BC.LftDead Γ β) ∧
      BC.Forgettable D Δ Γ Α' false u ∧ BC.Compat D u t)) ∨
  (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γ Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    BC.Ty.TgtAlong_m457I D τ P (.mutBorrow β τ'_p τ'_c) ∧ BC.LftSet.ArlBound Γ Α τ Α' ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γ Α' w (.mutBorrow β τ'_p τ'_c) → BC.SubtypeTF D Δ Γ Α σ' τ))

/-- **The target peels at a reached mutable borrow, tracked** (round m460A; the tracked twin of
    `BC.SubtypeTF.reachedMB_m413B`): from a TRACKED reached outcome (`TgtAlong_m457I τ P t`,
    `ArlBound Γ Α τ Α'`), undoing the target peels keeps the tracking: each peel appends a
    `peelMut` / `peelShr` / `peelRes` / `peelRB` step at the end (`TgtAlong_m457I.append_nil`), and
    SharedLoan-Right inserts its region, a lifetime of `t ⊆ τ` (`ArlBound.insert_of_mem_m457I`). -/
theorem BC.SubtypeTF.reachedMBTr_m460A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {a : Option Lifetime} {p c : BC.Ty} :
    ∀ (m : Nat) {Α' : BC.LftSet} {t : BC.Ty}, t.size < m →
      BC.SubtypeTF D Δ Γ Α' (.mutBorrow a p c) t → BC.SubtypeTF.DescTgt_m186B D Δ τ t →
      BC.Ty.TgtAlong_m457I D τ P t → BC.LftSet.ArlBound Γ Α τ Α' →
      (∀ w σ', BC.Ty.LoanReplaceFP σ P (.mutBorrow a p c) w σ' →
        BC.SubtypeTF D Δ Γ Α' w t → BC.SubtypeTF D Δ Γ Α σ' τ) →
      BC.SubtypeTF.ReachedMBTr_m460A D Δ Γ Α σ τ P (.mutBorrow a p c) := by
  intro m
  induction m with
  | zero =>
      intro Α' t ht
      exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
  intro Α' t ht h htg hT hB hrb
  have h₀ := h
  cases h with
  | refl he =>
      subst he
      exact .inr (.inr (.inr ⟨a, p, c, Α', h₀, htg, hT, hB, hrb⟩))
  | mutBorrow _ h1 =>
      subst h1
      exact .inr (.inr (.inr ⟨_, _, _, Α', h₀, htg, hT, hB, hrb⟩))
  | mutBorrowDeadRight h1 =>
      subst h1
      exact .inr (.inr (.inr ⟨_, _, _, Α', h₀, htg, hT, hB, hrb⟩))
  | shrBorrowDeadRight h1 hd hf hcomp =>
      subst h1
      exact .inr (.inr (.inl ⟨_, Α', htg, hrb, ⟨_, _, rfl, hd⟩, hf, hcomp⟩))
  | bot h0 h1 =>
      subst h0 h1
      exact .inl ⟨_, Α', h₀, hrb⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : BC.LftDead Γ ρ
      · rw [BC.LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [BC.Ty.size] at ht
          omega
        exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
          fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
      · exact .inr (.inl ⟨ρ, τ', Α', hρ, hsub, hf, fun w σ' hr hw => hrb w σ' hr
          (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hw)⟩)
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      refine ih hlt hsub (htg.trans .shrLoan) (hT.append_nil (.peelShr .nil))
        (hB.insert_of_mem_m457I fun z hz => hT.lifetimes_subset ?_)
        fun w σ' hr hw => hrb w σ' hr (.shrLoanRight rfl rfl hw)
      subst hz
      simp [BC.Ty.lifetimes]
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      have hlt : BC.Ty.size (.mutLoan (β >>= fun b => pure (BC.LftVar.free b)) τ_f) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resLoan) (hT.append_nil (.peelRes .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resLoanRight rfl hd hc₁ hc₂ hw hw₁ hw₂)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : BC.Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resBorrow) (hT.append_nil (.peelRB .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resBorrowRight rfl hw hwτ)
  | _ => simp only [reduceCtorEq] at *

end BorrowCheck.LLBCA
