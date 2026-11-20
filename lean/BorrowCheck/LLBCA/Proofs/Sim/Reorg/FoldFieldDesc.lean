module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLoanSpineCore250
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV

/-!
# The field descent along a loan path of the source (#15, round 32)

`reports/bc3-inv-fold15.md` §2.1. A trans-free subtyping `σ ≤ τ` whose source `σ` follows a path
`P` through structural heads, mutable and shared loans and if-then-else branches
(`BC.Ty.LoanAtFP`) to a node `u` is inverted node by node, the target arbitrary:

* at the source's node, its congruence (Subtype-Box, -Tuple, -Cons, -MutableBorrow,
  -MutableLoan, -SharedLoan, -IfThenElse; Subtype-Refl; Subtype-Cons-Adt into the instantiated
  field type) descends to the child;
* the source peels (Subtype-MutableLoan-Dead-Left, -SharedLoan-Dead-Left,
  -SharedLoan-Subsumed) descend into the loan's content against the same target;
* the target peels (Subtype-MutableLoan-Right, -RightForget at a dead region,
  -SharedLoan-Right, -ReservedLoan-Right, -ReservedBorrow-Right) keep the source;
* Subtype-Bot and Subtype-MutableLoan-RightForget at a region not dead end the descent
  (`BC.SubtypeTF.ArlPreJ`).

The outcome (`BC.SubtypeTF.FieldDescRes_fwv`) is `u` reached, or a node judgement at a prefix,
each with the rebuild of the subtyping for any replacement of the node (`BC.Ty.LoanReplaceFP`).
No index bookkeeping is kept: the self-typed WRAP-V-F (`Env.FoldWrapVStep.of_selfTyped`) has no
index-sensitive premise. The measure is lexicographic: the source's size, then the target's.
Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m186B): **`t` is a target node of the field descent from `τ`**: well
    formed whenever `τ` is (under well-formed declarations), with valid lifetimes in every context
    where `τ`'s are. -/
def SubtypeTF.DescTgt_m186B (D : DeclCtx) (Δ : TyVarCtx) (τ t : Ty) : Prop :=
  (D.WellFormed → τ.WellFormed D Δ → t.WellFormed D Δ) ∧
    ∀ Θ, τ.ValidLifetimes Θ → t.ValidLifetimes Θ

namespace SubtypeTF.DescTgt_m186B

variable {D : DeclCtx} {Δ : TyVarCtx}

theorem refl {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ τ τ := ⟨fun _ => id, fun _ => id⟩

theorem trans {τ τ' t : Ty} (h₁ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (h₂ : SubtypeTF.DescTgt_m186B D Δ τ' t) : SubtypeTF.DescTgt_m186B D Δ τ t :=
  ⟨fun hD hw => h₂.1 hD (h₁.1 hD hw), fun Θ hv => h₂.2 Θ (h₁.2 Θ hv)⟩

theorem box {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ (.box τ) τ :=
  ⟨fun _ hw => Ty.WellFormed.box_iff.mp hw, fun _ hv => Ty.ValidLifetimes_box.mp hv⟩

theorem mutBorrow {α : Option LftVar} {p c : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.mutBorrow α p c) c :=
  ⟨fun _ hw => (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1,
    fun _ hv => (Ty.ValidLifetimes_mutBorrow.mp hv).2.2⟩

theorem mutLoan {α : Option LftVar} {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ (.mutLoan α τ) τ :=
  ⟨fun _ hw => (Ty.WellFormed.mutLoan_iff.mp hw).1, fun _ hv => (Ty.ValidLifetimes_mutLoan.mp hv).2⟩

theorem shrLoan {α : Option LftVar} {τ : Ty} : SubtypeTF.DescTgt_m186B D Δ (.shrLoan α τ) τ :=
  ⟨fun _ hw => (Ty.WellFormed.shrLoan_iff.mp hw).1, fun _ hv => (Ty.ValidLifetimes_shrLoan.mp hv).2⟩

theorem ite0 {s : SymbolicId} {τ₀ τ₁ : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.ifThenElse s τ₀ τ₁) τ₀ :=
  ⟨fun _ hw => (Ty.WellFormed.ifThenElse_iff.mp hw).2.1,
    fun _ hv => (Ty.ValidLifetimes_ifThenElse.mp hv).1⟩

theorem ite1 {s : SymbolicId} {τ₀ τ₁ : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.ifThenElse s τ₀ τ₁) τ₁ :=
  ⟨fun _ hw => (Ty.WellFormed.ifThenElse_iff.mp hw).2.2,
    fun _ hv => (Ty.ValidLifetimes_ifThenElse.mp hv).2⟩

theorem tuple {τs : List Ty} {τ : Ty} (hm : τ ∈ τs) : SubtypeTF.DescTgt_m186B D Δ (.tuple τs) τ :=
  ⟨fun _ hw => Ty.WellFormed.tuple_iff.mp hw τ hm, fun _ hv => Ty.ValidLifetimes_tuple.mp hv τ hm⟩

theorem cons {T : String} {n : Nat} {τs υs : List Ty} {υ : Ty} (hm : υ ∈ υs) :
    SubtypeTF.DescTgt_m186B D Δ (.cons T n τs υs) υ :=
  ⟨fun _ hw => (Ty.WellFormed.cons_iff.mp hw).2.2 υ hm,
    fun _ hv => Ty.ValidLifetimes_cons.mp hv υ hm⟩

theorem resLoan {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) := by
  refine ⟨fun _ hw => ?_, fun _ hv => ?_⟩
  · obtain ⟨-, -, -, -, hf, -, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
    exact Ty.WellFormed.mutLoan_iff.mpr ⟨hf, hβ⟩
  · obtain ⟨-, hβ, -, -, hf⟩ := Ty.ValidLifetimes_resLoan.mp hv
    exact Ty.ValidLifetimes_mutLoan.mpr ⟨hβ, hf⟩

theorem resBorrow {α β : Option LftVar} {τ_p τ_f : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.resBorrow α τ_p β τ_f) (.mutBorrow β τ_f τ_p) := by
  refine ⟨fun _ hw => ?_, fun _ hv => ?_⟩
  · obtain ⟨hpf, hp, hf, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
    exact Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hpf, hf, hp, hβ⟩
  · obtain ⟨-, hβ, hp, hf⟩ := Ty.ValidLifetimes_resBorrow.mp hv
    exact Ty.ValidLifetimes_mutBorrow.mpr ⟨hβ, hf, hp⟩

theorem consAdt {T : String} {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
    {τs' : List Ty} (hT : D.HasTypeDecl T T_d) (hlen : τs'.length = T_d.typeVars.length)
    {k : Nat} (hk : k < (T_d.fieldTypes n αs' τs').length) :
    SubtypeTF.DescTgt_m186B D Δ (.adt T (αs'.map LftVar.ofOpt) τs') (T_d.fieldTypes n αs' τs')[k] := by
  refine ⟨fun hD hw => ?_, fun Θ hv => ?_⟩
  · obtain ⟨-, hτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
    exact TypeDecl.fieldTypes_wellFormed_of_args hD hT hlen.symm hτs k hk
  · obtain ⟨hαs, hτs⟩ := Ty.ValidLifetimes_adt.mp hv
    exact TypeDecl.fieldTypes_allLive
      (fun a ha => LftValidV_ofOpt.mp (hαs _ (List.mem_map_of_mem ha))) hτs n
      (List.getElem_mem hk)

end SubtypeTF.DescTgt_m186B

/-- Proof-only (round 32): the outcomes of the descent of `σ ≤ τ` along a path `P` of the source
    to `u`: `u` reached (below a target node `t`, at an index `Α'`), or a node judgement
    (`SubtypeTF.ArlPreJ`) at a prefix `P₁`; each with the rebuild for any replacement. Round
    m186B: in the first outcome `t` is a target node of the descent (`SubtypeTF.DescTgt_m186B`:
    well formed and valid where `τ` is); round m250A (m246C's X0, C4 of `reports/bc3-wI-m228-census.md`):
    so is the node `t` of the second outcome (the judgement's target, e.g. the dead borrow type of
    a Dead-Right crossing strictly above `u`). -/
def SubtypeTF.FieldDescRes_fwv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ t Α', SubtypeTF D Δ Γ Α' u t ∧ SubtypeTF.DescTgt_m186B D Δ τ t ∧
    ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧ SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    SubtypeTF.DescTgt_m186B D Δ τ t ∧
    ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ)

namespace SubtypeTF.FieldDescRes_fwv

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Through a target peel: the source unchanged, the rebuild composed. -/
theorem peel {Α Α' : LftSet} {σ τ τ' u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescRes_fwv D Δ Γ Α' σ τ' P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s τ' → SubtypeTF D Δ Γ Α s τ) :
    SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs, ht, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hr⟩
  · exact .inl ⟨t, Β, hs, hτ.trans ht, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hτ.trans ht, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩

/-- Through a source step `e` into the child `σ₀` (a congruence or a source peel). -/
theorem down {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h : SubtypeTF.FieldDescRes_fwv D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (e :: Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (e :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ (e :: P) u := by
  rcases h with ⟨t, Β, hs, ht, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hr⟩
  · refine .inl ⟨t, Β, hs, hτ.trans ht, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj, hτ.trans ht,
      fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

end SubtypeTF.FieldDescRes_fwv

/-- (round m250A, C4) **Trans-free inversion at a reserved-borrow target**: a mutable borrow type
    below a reserved-borrow type is below it by Subtype-ReservedBorrow-Right only, i.e. below the
    mutable borrow type `&β mut (τ_f | τ_p)`, with `τ_f` well formed (as
    `SubtypeTF.resBorrow_img_arlCases`, keeping the rule's well-formedness premise). -/
theorem SubtypeTF.mutBorrow_resBorrow_inv_m250A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option LftVar} {a' b : Option Lifetime} {p c τ_p τ_f : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow α p c)
      (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f)) :
    SubtypeTF D Δ Γ Α (.mutBorrow α p c) (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) ∧
      Ty.WellFormed D Δ τ_f := by
  cases h with
  | resBorrowRight h1 hsub hwf =>
      simp only [Ty.resBorrow.injEq] at h1
      obtain ⟨-, rfl, e, rfl⟩ := h1
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e'
      subst e'
      exact ⟨by simpa only [LftVar.monadLift_eq_ofOpt] using hsub, hwf⟩
  | _ => simp only [reduceCtorEq] at *

/-- (round m250A, C4 of `reports/bc3-wI-m228-census.md`, m246C's X0) **A reached outcome at a
    reserved-borrow image continues to the mutable-borrow type below it**: when the descent
    reaches a mutable borrow `u` at a target node `res(a', τ_p, b, τ_f)`, the judgement is
    Subtype-ReservedBorrow-Right (`SubtypeTF.mutBorrow_resBorrow_inv_m250A`), so `u` is reached at
    the target node `&b mut (τ_f | τ_p)` (`SubtypeTF.DescTgt_m186B.resBorrow`), with the rebuild
    composed through the same rule. So the slice "(F′) a reserved-borrow image" of the fold pass's
    residue is the mutable-borrow image case: Dead-Right below it is the branch `hdrt`. -/
theorem SubtypeTF.FieldDescRes_fwv.reachedResBorrow_m250A {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : LftSet} {σ τ : Ty} {P : PathElems} {α : Option LftVar} {p c : Ty}
    {a' b : Option Lifetime} {τ_p τ_f : Ty}
    (hs : SubtypeTF D Δ Γ Α' (.mutBorrow α p c)
      (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f))
    (ht : SubtypeTF.DescTgt_m186B D Δ τ (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f))
    (hr : ∀ w σ', Ty.LoanReplaceFP σ P (.mutBorrow α p c) w σ' →
      SubtypeTF D Δ Γ Α' w (.resBorrow (LftVar.ofOpt a') τ_p (LftVar.ofOpt b) τ_f) →
      SubtypeTF D Δ Γ Α σ' τ) :
    SubtypeTF D Δ Γ Α' (.mutBorrow α p c) (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) ∧
      SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) ∧
      ∀ w σ', Ty.LoanReplaceFP σ P (.mutBorrow α p c) w σ' →
        SubtypeTF D Δ Γ Α' w (.mutBorrow (LftVar.ofOpt b) τ_f τ_p) → SubtypeTF D Δ Γ Α σ' τ := by
  obtain ⟨hs', hwf⟩ := SubtypeTF.mutBorrow_resBorrow_inv_m250A hs
  refine ⟨hs', ht.trans .resBorrow, fun w σ' hrep hw => hr w σ' hrep ?_⟩
  exact .resBorrowRight (α := a') (β := b) (τ_p := τ_p) (τ_f := τ_f)
    (by simp only [LftVar.monadLift_eq_ofOpt]) (by simpa only [LftVar.monadLift_eq_ofOpt] using hw)
    hwf

/-- A closed lifetime variable is a lifted lifetime. -/
theorem LftVar.closed_lift_fwv {α : Option LftVar} (h : LftVar.ClosedIn [] α) :
    ∃ a : Option Lifetime, (a : Option LftVar) = α := by
  rcases α with _ | (x | ⟨d, i⟩)
  · exact ⟨none, rfl⟩
  · exact ⟨some x, rfl⟩
  · simp [LftVar.ClosedIn] at h

/-- **Subtype-Refl decomposed by congruences along a path through loans**. -/
theorem LoanCongrFP.refl_fwv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P u}, Ty.LoanAtFP σ P u → σ.WellFormed D Δ → ∀ {Α : LftSet},
      ∃ Α', LoanCongrFP D Δ Γ Α σ σ P u u Α' := by
  intro σ P u h
  induction h with
  | nil => exact fun _ {Α} => ⟨Α, .nil (.refl rfl)⟩
  | box _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.box_iff.mp hw) (Α := Α)
      exact ⟨Α', .box h⟩
  | tuple hget _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget)) (Α := Α)
      exact ⟨Α', .tuple hget hget rfl (fun _ _ => .refl rfl) h⟩
  | cons hget _ ih =>
      intro hw Α
      obtain ⟨hτs, -, hυs⟩ := Ty.WellFormed.cons_iff.mp hw
      obtain ⟨Α', h⟩ := ih (hυs _ (List.mem_of_getElem? hget)) (Α := Α)
      exact ⟨Α', .cons hget hget rfl (fun _ _ => Compat.reflOld rfl) rfl (fun _ _ => .refl rfl)
        (fun j hj => hτs _ (List.getElem_mem hj)) h⟩
  | mutBorrow _ ih =>
      intro hw Α
      obtain ⟨-, hwp, hwc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      obtain ⟨Α', h⟩ := ih hwc (Α := LftSet.filterLe Γ a Α)
      exact ⟨Α', .mutBorrow (LftLe.reflOld rfl) (.refl rfl) hwp h⟩
  | mutLoan _ ih =>
      intro hw Α
      obtain ⟨hwc, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      obtain ⟨Α', h⟩ := ih hwc (Α := Α)
      exact ⟨Α', .mutLoan (LftLe.reflOld rfl) h⟩
  | shrLoan _ ih =>
      intro hw Α
      obtain ⟨hwc, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      obtain ⟨Α', h⟩ := ih hwc (Α := insert a Α)
      exact ⟨Α', .shrLoan (LftLe.reflOld rfl) h⟩
  | ite0 _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 (Α := Α)
      exact ⟨Α', .ite0 (.refl rfl) h⟩
  | ite1 _ ih =>
      intro hw Α
      obtain ⟨Α', h⟩ := ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 (Α := Α)
      exact ⟨Α', .ite1 (.refl rfl) h⟩

/-- **The field descent along a loan path of the source** (`reports/bc3-inv-fold15.md` §2.1):
    see the module docstring. By induction on the source's size, then the target's. -/
theorem SubtypeTF.fieldDesc_fwv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (n m : Nat) {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      σ.size < n → τ.size < m → Ty.LoanAtFP σ P u → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.FieldDescRes_fwv D Δ Γ Α σ τ P u := by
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
  -- a source child: any target
  have child : ∀ {Α₀ : LftSet} {σ₀ τ₀ : Ty} {P₀ : PathElems}, σ₀.size < σ.size →
      Ty.LoanAtFP σ₀ P₀ u → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ Α₀ σ₀ τ₀ →
      SubtypeTF.FieldDescRes_fwv D Δ Γ Α₀ σ₀ τ₀ P₀ u := fun {_ _ τ₀ _} hlt hσ₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hσ₀ hw₀ h₀
  cases P with
  | nil =>
      cases hσ.nil_inv
      refine .inl ⟨τ, Α, h, .refl, fun w σ' hr hw => ?_⟩
      cases hr
      exact hw
  | cons e P =>
  cases h with
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := LoanCongrFP.refl_fwv (Γ := Γ) (Α := Α) hσ hwf
      exact .inl ⟨u, Α', hcg.leaf,
        ⟨fun _ hw' => hσ.wellFormed hw', fun _ hv => hσ.allValid hv⟩, fun w σ' hr hw => hcg.replace hr hw⟩
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      have hw := Ty.WellFormed.ifThenElse_iff.mp hwf
      cases hσ with
      | ite0 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc₀).down .ite0 .ite0
            fun hr => ?_
          cases hr with
          | ite0 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc hc₁⟩
      | ite1 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.2 hc₁).down .ite1 .ite1
            fun hr => ?_
          cases hr with
          | ite1 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc₀ hc⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      subst h0 h1
      cases hσ with
      | mutBorrow hσ' =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutBorrow .mutBorrow
            fun hr => ?_
          cases hr with
          | mutBorrow hr' => exact ⟨_, hr', fun hc' => .mutBorrow rfl rfl hge hp hc' hwfp⟩
  | mutLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutLoan .mutLoan
            fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoan rfl rfl hle hc'⟩
  | shrLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .shrLoan .shrLoan
            fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoan rfl rfl hle hc'⟩
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      simp only [LftVar.monadLift_eq_ofOpt] at hsub hm
      have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      have hτ : SubtypeTF.DescTgt_m186B D Δ
          (.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c
            (β >>= fun a => pure (LftVar.free a)) τ_f) (.mutLoan (LftVar.ofOpt β) τ_f) := by
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]
        exact .resLoan
      exact (ihm hn hlt hσ hwf hsub).peel hτ fun h' => .resLoanRight (α := α) (β := β)
        (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
        (by simpa only [LftVar.monadLift_eq_ofOpt] using h') hw₁ hw₂
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .resBorrow fun h' => .resBorrowRight rfl h' hwτ
  | shrLoanSubsumed h0 h1 hβ hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .shrLoan
            fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanSubsumed rfl rfl hβ hle hc'⟩
  | box h0 h1 hc =>
      subst h0 h1
      cases hσ with
      | box hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ'
            (Ty.WellFormed.box_iff.mp hwf) hc).down .box .box fun hr => ?_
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
            hc).down (.tuple (List.getElem_mem _)) (fun h => .tuple hget h) fun hr => ?_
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
        fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | mutLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .mutLoan
            fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hd hc'⟩
  | shrLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .shrLoan
            fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanDeadLeft rfl rfl hd hc'⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        exact (ihm hn hlt hσ hwf hsub).peel .mutLoan (.mutLoanRight rfl rfl)
      · exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil,
          .inr (.inl ⟨ρ, τ', rfl, hρ, hsub, hf⟩),
          by simpa only [LftVar.monadLift_eq_ofOpt] using SubtypeTF.DescTgt_m186B.refl,
          fun w σ' hr hw => by
            cases hr
            simpa only [LftVar.monadLift_eq_ofOpt] using hw⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .mutLoan (.mutLoanRight rfl rfl)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .shrLoan (.shrLoanRight rfl rfl)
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
            (List.mem_of_getElem? hget)) hc).down (.cons (List.getElem_mem _)) (fun h => .cons hget h) fun hr => ?_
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
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down (by subst hf; exact .consAdt hd hlenTV _) (fun h => .cons hget h) fun hr => ?_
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
  | mutBorrowDeadRight h1 hd hf _ hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩), .refl,
        fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | shrBorrowDeadRight h1 hd hf hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩), .refl,
        fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | _ =>
      subst_vars
      cases hσ

/-- A path through loans reads one node. -/
theorem Ty.LoanAtFP.det_fwv : ∀ {τ P u u'}, Ty.LoanAtFP τ P u → Ty.LoanAtFP τ P u' →
    u = u' := by
  intro τ P u u' h
  induction h with
  | nil => exact fun h' => h'.nil_inv.symm
  | box _ ih =>
      intro h'
      cases h' with
      | box h' => exact ih h'
  | tuple hget _ ih =>
      intro h'
      cases h' with
      | tuple hget' h' =>
          rw [hget] at hget'
          cases hget'
          exact ih h'
  | cons hget _ ih =>
      intro h'
      cases h' with
      | cons hget' h' =>
          rw [hget] at hget'
          cases hget'
          exact ih h'
  | mutBorrow _ ih =>
      intro h'
      cases h' with
      | mutBorrow h' => exact ih h'
  | mutLoan _ ih =>
      intro h'
      cases h' with
      | mutLoan h' => exact ih h'
  | shrLoan _ ih =>
      intro h'
      cases h' with
      | shrLoan h' => exact ih h'
  | ite0 _ ih =>
      intro h'
      cases h' with
      | ite0 h' => exact ih h'
  | ite1 _ ih =>
      intro h'
      cases h' with
      | ite1 h' => exact ih h'

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The empty BC prefix of a path through loans: the value itself. -/
private theorem Value.SLPathFP.split_nil_fwv {v : Value} {R : PathElems} {R' P₂ : BC.PathElems}
    (h : v.SLPathFP R R') (hP : R' = [] ++ P₂) :
    ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.SLPathFP R₁ [] ∧ ∀ {N}, Read v R₁ N → N.SLPathFP R₂ P₂ :=
  ⟨[], R, rfl, .nil, fun hr => by
    cases Read.det hr (.base rfl rfl)
    rw [List.nil_append] at hP
    exact hP ▸ h⟩

/-- **A split of the BC path of a path through loans is the image of a split of the path**
    (a hidden shared loan's `.loan` goes with either side). -/
theorem Value.SLPathFP.split_fwv {v : Value} {R : PathElems} {R' : BC.PathElems}
    (h : v.SLPathFP R R') : ∀ {P₁ P₂ : BC.PathElems}, R' = P₁ ++ P₂ →
      ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.SLPathFP R₁ P₁ ∧ ∀ {N}, Read v R₁ N → N.SLPathFP R₂ P₂ := by
  induction h with
  | nil =>
      intro P₁ P₂ hP
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hP.symm
      exact Value.SLPathFP.split_nil_fwv .nil rfl
  | @box v P P' h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.box h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.deref :: R₁, R₂, rfl, .box hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.mutBorrow h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.deref :: R₁, R₂, rfl, .mutBorrow hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @tuple vs i v P P' hget h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.tuple hget h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.field i :: R₁, R₂, rfl, .tuple hget hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.adt hget h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.field i :: R₁, R₂, rfl, .adt hget hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @fakeMutLoan α v P P' h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.fakeMutLoan h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.loan :: R₁, R₂, rfl, .fakeMutLoan hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @shrLoanVis ℓ α v P P' h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.shrLoanVis h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.loan :: R₁, R₂, rfl, .shrLoanVis hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @shrLoanHid ℓ α v P P' h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.shrLoanHid h') hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.loan :: R₁, R₂, rfl, .shrLoanHid hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @iteT s v τ_i_0 τ P P' h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.iteT h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.ifThenElse :: R₁, R₂, rfl, .iteT hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr
  | @iteF s v τ_i_0 τ P P' h' ih =>
      intro P₁ P₂ hP
      rcases P₁ with _ | ⟨x, P₁⟩
      · exact Value.SLPathFP.split_nil_fwv (.iteF h') hP
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨R₁, R₂, rfl, hs, hrest⟩ := ih hP
      refine ⟨.ifThenElse :: R₁, R₂, rfl, .iteF hs, fun hr => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest hcr

/-- **WRAP-V-F at the node judgement ending the field descent** (round 32,
    `reports/bc3-inv-fold15.md` §2.2): the pass's borrow `M` lies at a path `R` of the field `k`
    through structural heads, fake mutable loans, shared loans and if-then-else branches
    (`Value.SLPathFP`, BC image `R'`), and the descent of the field typing along `R'`
    (`BC.SubtypeTF.fieldDesc_fwv`) ends at a prefix `P₁` by Subtype-MutableLoan-RightForget at a
    region `ρ` not dead. The node `N` of the field at the matching prefix is wrapped as the
    self-typed `VML(ρ, ρ, N, toBC N, [])` over the loan spine (`Env.FoldWrapVStep.of_selfTyped`),
    the field re-checked by the descent's rebuild with the leaf `BC.SubtypeTF.selfRecheck_fwv`. -/
theorem Env.FoldWrapVStep.of_fieldDesc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {R' P₁ P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsR : vs[k].SLPathFP R R') (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ R) (hvR : vs[k].NoVmlAlong R) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hPe : R' = P₁ ++ P₂) (hst : BC.Ty.LoanAtFP vs[k].toBC P₁ u₁)
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := Value.SLPathFP.split_fwv hsR hPe
  obtain ⟨N, hrN, hR₂⟩ := hrM.split
  cases BC.Ty.LoanAtFP.det_fwv hst (hs₁.read_toBC hrN)
  refine Env.FoldWrapVStep.of_selfTyped hwf hhw hcur hget hQ hrK hk hs₁.loanSpine hrN hρl hfg
    (fun T_d' hT' hk'' f' hwv => ?_)
    ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, hR₂, fun hb => hbR (List.mem_append_right _ hb),
      hvR.drop hrN⟩
  cases hT.unique hT'
  have hrep := hs₁.write_toBC hrN hwv
  have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
    simp [Value.toBC, latestFuture]
  have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
    hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
  exact (hrb _ _ hrep hleaf).toSubtype

/-- **WRAP-V-F₀ at the end of a field descent** (the realization step):
    `Env.FoldWrapVStep.of_fieldDesc`. -/
theorem Env.FoldWrapVStep₀.of_fieldDesc₀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {R' P₁ P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsR : vs[k].SLPathFP R R') (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ R) (hvR : vs[k].NoVmlAlong R) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hPe : R' = P₁ ++ P₂) (hst : BC.Ty.LoanAtFP vs[k].toBC P₁ u₁)
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldWrapVStep₀ D Δ Γ Ω (Ω.update i out) :=
  (Env.FoldWrapVStep.of_fieldDesc hwf hhw hcur hget hQ hrK hk hsR hrM hbR hvR hT hk' hPe hst hρ
    hkill hfg hrb).imp fun _ h => h.to₀

/-- **The field descent applies to every folded field** (round 32): the field typing of a
    well-formed folded value `K`, at `K`'s index `Α`, inverts along the BC image `R'` of a path `R`
    through loans of the field `k` to the node `u` there (`BC.SubtypeTF.fieldDesc_fwv`): `u`'s
    image is reached, or a node judgement (Subtype-Bot, RightForget at a region not dead) ends the
    descent at a prefix. `Env.FoldWrapVStep.of_fieldDesc` consumes the RightForget outcome. -/
theorem Value.fieldDesc_of_wf_fwv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {R : PathElems} {R' : BC.PathElems} {u : Value} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    (hk : k < vs.length) (hsR : vs[k].SLPathFP R R') (hru : Read vs[k] R u) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.FieldDescRes_fwv D Δ.toBC Γh Α vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' u.toBC := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  exact ⟨T_d, hT, hk', BC.SubtypeTF.fieldDesc_fwv _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hsR.read_toBC hru) hfwf ((hty trivial k hk hk').toTransFree hD hfwf)⟩

end BorrowCheck.LLBCA

end
