module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF509a

/-! # The value side of a fold-field re-check, layer by layer (round m521B)

Proof-only (`reports/bc3-wB-m521.md`, R10.3 round I: case (i) of `reports/bc3-wI-m517.md`).
A fold-pass move rewrites a node at a loan path of a folded field; R10.3 types the old field at
`∅`, the move's own premise re-checks the new field at the fold's value index. To carry R10.3 we
rebuild the new field at `∅` by following the `∅` derivation (`BC.CDC_m521B`, next file) and
consulting the value side only for what it decides alone:

* `BC.Ty.SrcSeg_m521B σ x`: `σ` is a stack of mutable / shared loans over a node `x` that is not
  a loan (nor a reserved node nor a symbolic value);
* `BC.VProf_m521B x Γ τ` (**the value profile**): how a derivation of `σ ≤ τ` (`σ` the loans over
  `x`) consumes the LAYERS of the target `τ` — every mutable-loan layer by
  Subtype-MutableLoan-Right / congruence (`mlr`) or by RightForget (`rf`, with the
  forgettability of `x` inside and the rest in the killed context), shared layers (`slr`),
  reserved loan / borrow layers — down to the relation of `x` itself with the stripped target
  (`base`, at some index). It forgets where the source loans were consumed: source loans are
  handled by the `∅` side.

`BC.SubtypeTF.vprof_m521B` extracts the profile from any trans-free derivation; `toSub` rebuilds a
derivation at ANY index from the profile of an index-free node. -/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m521B): a source head that is not a loan, a reserved node or a symbolic
    value (no source peel and no source-loan congruence applies to it). -/
def Ty.NoLoanHead_m521B : Ty → Prop
  | .mutLoan .. | .shrLoan .. | .resLoan .. | .resBorrow .. | .symbolic .. => False
  | _ => True

/-- Proof-only (round m521B): a type that is not a layer of a target (mutable / shared / reserved
    loan, reserved borrow). -/
def Ty.NotLayer_m521B : Ty → Prop
  | .mutLoan .. | .shrLoan .. | .resLoan .. | .resBorrow .. => False
  | _ => True

theorem Ty.NoLoanHead_m521B.notLayer {x : Ty} (h : x.NoLoanHead_m521B) : x.NotLayer_m521B := by
  cases x with
  | mutLoan | shrLoan | resLoan | resBorrow => exact h.elim
  | lit | symbolic | var | box | tuple | adt | cons | mutBorrow | shrBorrow | bot | ifThenElse
  | fnPtr | variants => trivial

/-- Proof-only (round m521B): `σ` is a stack of mutable / shared loans over `x`, which is not a
    loan. -/
inductive Ty.SrcSeg_m521B : Ty → Ty → Prop
  | base {x : Ty} : x.NoLoanHead_m521B → Ty.SrcSeg_m521B x x
  | mutLoan {α : Option LftVar} {σ x : Ty} : Ty.SrcSeg_m521B σ x → Ty.SrcSeg_m521B (.mutLoan α σ) x
  | shrLoan {α : Option LftVar} {σ x : Ty} : Ty.SrcSeg_m521B σ x → Ty.SrcSeg_m521B (.shrLoan α σ) x

namespace Ty.SrcSeg_m521B

/-- A source whose head is not a loan is its own segment's node. -/
theorem eq_of_noLoan {σ x : Ty} (h : Ty.SrcSeg_m521B σ x) (hσ : σ.NoLoanHead_m521B) : x = σ := by
  cases h with
  | base => rfl
  | mutLoan => exact hσ.elim
  | shrLoan => exact hσ.elim

theorem mutLoan_inv {α : Option LftVar} {σ x : Ty} (h : Ty.SrcSeg_m521B (.mutLoan α σ) x) :
    Ty.SrcSeg_m521B σ x := by
  cases h with
  | base hn => exact hn.elim
  | mutLoan h => exact h

theorem shrLoan_inv {α : Option LftVar} {σ x : Ty} (h : Ty.SrcSeg_m521B (.shrLoan α σ) x) :
    Ty.SrcSeg_m521B σ x := by
  cases h with
  | base hn => exact hn.elim
  | shrLoan h => exact h

/-- The node of a segment is not a loan. -/
theorem noLoan {σ x : Ty} (h : Ty.SrcSeg_m521B σ x) : x.NoLoanHead_m521B := by
  induction h with
  | base hx => exact hx
  | mutLoan _ ih => exact ih
  | shrLoan _ ih => exact ih

/-- The forgettability inside of a segment is that of its node (inside, the index is inert). -/
theorem forg_down (hD : D.WellFormed) {Γ : LftCtx} {σ x : Ty} (h : Ty.SrcSeg_m521B σ x) :
    ∀ {Β : LftSet}, σ.WellFormed D Δ → Forgettable D Δ Γ Β true σ → Forgettable D Δ Γ ∅ true x := by
  induction h with
  | base => exact fun _ hf => hf.change_alpha_inside
  | mutLoan _ ih =>
      intro Β hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro Β hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1

/-- The forgettability inside of a segment's node gives that of the segment (loans are
    forgettable inside). -/
theorem forg_up {Γ : LftCtx} {σ x : Ty} (h : Ty.SrcSeg_m521B σ x) :
    ∀ {Β Β' : LftSet}, σ.WellFormed D Δ → Forgettable D Δ Γ Β true x →
      Forgettable D Δ Γ Β' true σ := by
  induction h with
  | base => exact fun _ hf => hf.change_alpha_inside
  | mutLoan _ ih =>
      intro Β Β' hw hf
      obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      exact .mutLoan rfl (ih hw₀ hf) (.inl rfl)
  | shrLoan _ ih =>
      intro Β Β' hw hf
      obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
      exact .shrLoan rfl (ih hw₀ hf) (.inl rfl)

/-- Every node of a loan path above a non-loan node has a segment. -/
theorem of_loanAt {σ u : Ty} {P : PathElems} (h : Ty.LoanAtFP σ P u) (hu : ∃ x, Ty.SrcSeg_m521B u x) :
    ∃ x, Ty.SrcSeg_m521B σ x := by
  induction h with
  | nil => exact hu
  | box => exact ⟨_, .base trivial⟩
  | tuple => exact ⟨_, .base trivial⟩
  | cons => exact ⟨_, .base trivial⟩
  | variants => exact ⟨_, .base trivial⟩
  | mutBorrow => exact ⟨_, .base trivial⟩
  | ite0 => exact ⟨_, .base trivial⟩
  | ite1 => exact ⟨_, .base trivial⟩
  | mutLoan _ ih =>
      obtain ⟨x, hx⟩ := ih hu
      exact ⟨x, .mutLoan hx⟩
  | shrLoan _ ih =>
      obtain ⟨x, hx⟩ := ih hu
      exact ⟨x, .shrLoan hx⟩

/-- The same for the result of a replacement. -/
theorem of_replace {σ u w σ' : Ty} {P : PathElems} (h : Ty.LoanReplaceFP σ P u w σ')
    (hw : ∃ x, Ty.SrcSeg_m521B w x) : ∃ x, Ty.SrcSeg_m521B σ' x := by
  induction h with
  | nil => exact hw
  | box => exact ⟨_, .base trivial⟩
  | tuple => exact ⟨_, .base trivial⟩
  | cons => exact ⟨_, .base trivial⟩
  | variants => exact ⟨_, .base trivial⟩
  | mutBorrow => exact ⟨_, .base trivial⟩
  | ite0 => exact ⟨_, .base trivial⟩
  | ite1 => exact ⟨_, .base trivial⟩
  | mutLoan _ ih =>
      obtain ⟨x, hx⟩ := ih hw
      exact ⟨x, .mutLoan hx⟩
  | shrLoan _ ih =>
      obtain ⟨x, hx⟩ := ih hw
      exact ⟨x, .shrLoan hx⟩

end Ty.SrcSeg_m521B

/-- Proof-only (round m521B): **the value profile** of a source with node `x` against a target
    (module docstring). -/
inductive VProf_m521B (D : DeclCtx) (Δ : TyVarCtx) (x : Ty) : LftCtx → Ty → Prop
  | base {Γ : LftCtx} {Β : LftSet} {t : Ty} :
      t.NotLayer_m521B → SubtypeTF D Δ Γ Β x t → VProf_m521B D Δ x Γ t
  | mlr {Γ : LftCtx} {a : Option LftVar} {τ' : Ty} :
      VProf_m521B D Δ x Γ τ' → VProf_m521B D Δ x Γ (.mutLoan a τ')
  | rf {Γ : LftCtx} {a : Option LftVar} {τ' : Ty} :
      Forgettable D Δ Γ ∅ true x → VProf_m521B D Δ x (Γ.killOpt (LftVar.toFree? a)) τ' →
      VProf_m521B D Δ x Γ (.mutLoan a τ')
  | slr {Γ : LftCtx} {a : Option LftVar} {τ' : Ty} :
      VProf_m521B D Δ x Γ τ' → VProf_m521B D Δ x Γ (.shrLoan a τ')
  | resLoanR {Γ : LftCtx} {a b : Option LftVar} {τ_p τ_c τ_f : Ty} :
      LftDead Γ (LftVar.toFree? a) → Compat D τ_p τ_c → Compat D τ_c τ_f →
      Ty.WellFormed D Δ τ_p → Ty.WellFormed D Δ τ_c →
      VProf_m521B D Δ x Γ (.mutLoan b τ_f) → VProf_m521B D Δ x Γ (.resLoan a τ_p τ_c b τ_f)
  | resBorrowR {Γ : LftCtx} {Β : LftSet} {a b : Option LftVar} {τ_p τ_f : Ty} :
      SubtypeTF D Δ Γ Β x (.mutBorrow b τ_f τ_p) → Ty.WellFormed D Δ τ_f →
      VProf_m521B D Δ x Γ (.resBorrow a τ_p b τ_f)

namespace VProf_m521B

/-- **A profile of an index-free node gives its typing at any index**: the layers are
    re-consumed as the profile says (RightForget with the node's forgettability, inert inside),
    the node relates to the stripped target at the wanted index by index-freeness. -/
theorem toSub {x : Ty} {Γ : LftCtx} {t : Ty} (h : VProf_m521B D Δ x Γ t) :
    (∀ Γ'' Β Β' y, Ctx.Le Γ Γ'' → SubtypeTF D Δ Γ'' Β x y → SubtypeTF D Δ Γ'' Β' x y) →
    t.WellFormed D Δ → ∀ Α, SubtypeTF D Δ Γ Α x t := by
  induction h with
  | base _ hs =>
      intro hfree _ Α
      exact hfree _ _ _ _ (Ctx.Le.refl _) hs
  | @mlr Γ a τ' _ ih =>
      intro hfree hw Α
      obtain ⟨hw', hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨ρ, rfl⟩ := LftVar.closed_lift_fwv hcl
      exact .mutLoanRight rfl rfl (ih hfree hw' Α)
  | @rf Γ a τ' hfx _ ih =>
      intro hfree hw Α
      obtain ⟨hw', hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨ρ, rfl⟩ := LftVar.closed_lift_fwv hcl
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at ih
      refine .mutLoanRightForget rfl rfl ?_ hfx.change_alpha_inside
      exact ih (fun Γ'' Β Β' y hle hs => hfree Γ'' Β Β' y ((Ctx.Le.kill_self Γ ρ).trans hle) hs) hw' Α
  | @slr Γ a τ' _ ih =>
      intro hfree hw Α
      obtain ⟨hw', hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨ρ, rfl⟩ := LftVar.closed_lift_fwv hcl
      exact .shrLoanRight rfl rfl (ih hfree hw' _)
  | @resLoanR Γ a b τ_p τ_c τ_f hd hc₁ hc₂ hw₁ hw₂ _ ih =>
      intro hfree hw Α
      cases hw with
      | resLoan hv _ _ _ _ hτf =>
          injection hv with e1 e2 e3 e4 e5
          subst e1 e2 e3 e4 e5
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hd
          exact .resLoanRight rfl hd hc₁ hc₂
            (ih hfree (Ty.WellFormed.mutLoan_iff.mpr ⟨hτf, by simp⟩) Α) hw₁ hw₂
      | _ => simp_all
  | @resBorrowR Γ Β a b τ_p τ_f hs hwf =>
      intro hfree hw Α
      cases hw with
      | resBorrow hv _ _ _ =>
          injection hv with e1 e2 e3 e4
          subst e1 e2 e3 e4
          exact .resBorrowRight rfl (hfree _ _ _ _ (Ctx.Le.refl _) hs) hwf
      | _ => simp_all

end VProf_m521B

/-- Subtype-Refl's profile: every layer of the segment consumed by its own source loan. -/
theorem Ty.SrcSeg_m521B.vprofRefl {σ x : Ty} (h : Ty.SrcSeg_m521B σ x) :
    ∀ {Γ : LftCtx}, σ.WellFormed D Δ → VProf_m521B D Δ x Γ σ := by
  induction h with
  | base hx => exact fun _ => .base hx.notLayer (Β := ∅) (.refl rfl)
  | mutLoan _ ih => exact fun hw => .mlr (ih (Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoan _ ih => exact fun hw => .slr (ih (Ty.WellFormed.shrLoan_iff.mp hw).1)

/-- **The value profile of a trans-free derivation** whose source is a segment (round m521B): by
    induction on the source's size, then the target's. A Dead-Right / `⊥` judgement at a source
    loan is pushed below the loan (a loan forgettable outside an indirection peels). -/
theorem SubtypeTF.vprof_m521B (hD : D.WellFormed) :
    ∀ (n m : Nat) {Γ : LftCtx} {Β : LftSet} {σ τ x : Ty}, σ.size < n → τ.size < m →
      Ty.SrcSeg_m521B σ x → σ.WellFormed D Δ → SubtypeTF D Δ Γ Β σ τ →
      VProf_m521B D Δ x Γ τ := by
  intro n
  induction n with
  | zero =>
      intro m Γ Β σ τ x hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ihn =>
  intro m
  induction m with
  | zero =>
      intro Γ Β σ τ x _ hm
      exact absurd hm (Nat.not_lt_zero _)
  | succ m ihm =>
  intro Γ Β σ τ x hn hm hs hw h
  have child : ∀ {Γ₀ : LftCtx} {Β₀ : LftSet} {σ₀ τ₀ : Ty}, σ₀.size < σ.size →
      Ty.SrcSeg_m521B σ₀ x → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ₀ Β₀ σ₀ τ₀ →
      VProf_m521B D Δ x Γ₀ τ₀ := fun {_ _ _ τ₀} hlt hs₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hs₀ hw₀ h₀
  have hbase : σ.NoLoanHead_m521B → τ.NotLayer_m521B → VProf_m521B D Δ x Γ τ := fun hσ hτ => by
    rw [hs.eq_of_noLoan hσ]
    exact .base hτ h
  cases h with
  | refl he =>
      subst he
      exact hs.vprofRefl hw
  | literalValue h0 h1 =>
      exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | ifThenElse h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | mutBorrow h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | shrBorrow h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | box h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | tuple h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | adt h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | cons h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | consAdt _ h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | variants h0 h1 | consVariants h0 h1 | variantsAdt h0 h1 | adtVariants h0 h1
  | variantsStruct h0 h1 | variantsCons h0 h1 =>
      exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | adtStruct _ h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | adtStructAdt _ h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | fnPtr h0 h1 => exact hbase (by rw [h0]; trivial) (by rw [h1]; trivial)
  | symbolicElim h0 =>
      subst h0
      cases hs with
      | base hx => exact hx.elim
  | symbolicSubtype h0 =>
      subst h0
      cases hs with
      | base hx => exact hx.elim
  | symbolicLeft h0 =>
      subst h0
      cases hs with
      | base hx => exact hx.elim
  | resLoan h0 =>
      subst h0
      cases hs with
      | base hx => exact hx.elim
  | resBorrow h0 =>
      subst h0
      cases hs with
      | base hx => exact hx.elim
  | resLoanLeft h0 =>
      subst h0
      cases hs with
      | base hx => exact hx.elim
  | resBorrowLeft h0 =>
      subst h0
      cases hs with
      | base hx => exact hx.elim
  | mutLoan h0 h1 _ hc =>
      subst h0 h1
      exact .mlr (child (by simp only [Ty.size]; omega) hs.mutLoan_inv
        (Ty.WellFormed.mutLoan_iff.mp hw).1 hc)
  | shrLoan h0 h1 _ hc =>
      subst h0 h1
      exact .slr (child (by simp only [Ty.size]; omega) hs.shrLoan_inv
        (Ty.WellFormed.shrLoan_iff.mp hw).1 hc)
  | shrLoanSubsumed h0 h1 _ _ hc =>
      subst h0 h1
      exact child (by simp only [Ty.size]; omega) hs.shrLoan_inv
        (Ty.WellFormed.shrLoan_iff.mp hw).1 hc
  | mutLoanDeadLeft h0 h1 _ hc =>
      subst h0 h1
      exact child (by simp only [Ty.size]; omega) hs.mutLoan_inv
        (Ty.WellFormed.mutLoan_iff.mp hw).1 hc
  | shrLoanDeadLeft h0 h1 _ hc =>
      subst h0 h1
      exact child (by simp only [Ty.size]; omega) hs.shrLoan_inv
        (Ty.WellFormed.shrLoan_iff.mp hw).1 hc
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      have hlt : Ty.size (.mutLoan (β : Option LftVar) τ_f) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      exact .resLoanR (by simpa only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] using hd)
        hc₁ hc₂ hw₁ hw₂ (ihm hn hlt hs hw hsub)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : Ty.size (.mutBorrow (β : Option LftVar) τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      have hv := ihm hn hlt hs hw hsub
      cases hv with
      | base _ hs' => exact .resBorrowR hs' hwτ
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      refine .rf (hs.forg_down hD hw hf) ?_
      simpa only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] using ihm hn hlt hs hw hsub
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact .mlr (ihm hn hlt hs hw hsub)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact .slr (ihm hn hlt hs hw hsub)
  | bot h0 h1 hf hc hwb =>
      subst h0 h1
      cases hs with
      | base hx => exact .base trivial (.bot rfl rfl hf hc hwb)
      | mutLoan hs₀ =>
          obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
          obtain ⟨a', rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hw
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          exact child (by simp only [Ty.size]; omega) hs₀ hw₀
            (.bot rfl rfl hfh.2.1 (Compat.trans hc (Compat.mutLoan rfl Compat.refl)) hwb)
      | shrLoan hs₀ =>
          obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
          obtain ⟨a', rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hw
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          exact child (by simp only [Ty.size]; omega) hs₀ hw₀
            (.bot rfl rfl hfh.2.1 (Compat.trans hc (Compat.shrLoan rfl Compat.refl)) hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      subst h1
      cases hs with
      | base hx => exact .base trivial (.mutBorrowDeadRight rfl hd hf hpc hc)
      | mutLoan hs₀ =>
          obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
          obtain ⟨a', rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hw
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          exact child (by simp only [Ty.size]; omega) hs₀ hw₀ (.mutBorrowDeadRight rfl hd hfh.2.1 hpc
            (Compat.trans (Compat.symm (Compat.mutLoan rfl Compat.refl)) hc))
      | shrLoan hs₀ =>
          obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
          obtain ⟨a', rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hw
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          exact child (by simp only [Ty.size]; omega) hs₀ hw₀ (.mutBorrowDeadRight rfl hd hfh.2.1 hpc
            (Compat.trans (Compat.symm (Compat.shrLoan rfl Compat.refl)) hc))
  | shrBorrowDeadRight h1 hd hf hc =>
      subst h1
      cases hs with
      | base hx => exact .base trivial (.shrBorrowDeadRight rfl hd hf hc)
      | mutLoan hs₀ =>
          obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hw
          obtain ⟨a', rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hw
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          exact child (by simp only [Ty.size]; omega) hs₀ hw₀ (.shrBorrowDeadRight rfl hd hfh.2.1
            (Compat.trans (Compat.symm (Compat.mutLoan rfl Compat.refl)) hc))
      | shrLoan hs₀ =>
          obtain ⟨hw₀, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hw
          obtain ⟨a', rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hw
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          exact child (by simp only [Ty.size]; omega) hs₀ hw₀ (.shrBorrowDeadRight rfl hd hfh.2.1
            (Compat.trans (Compat.symm (Compat.shrLoan rfl Compat.refl)) hc))

/-- `BC.SubtypeTF.vprof_m521B` with the size bounds discharged. -/
theorem SubtypeTF.vprof'_m521B (hD : D.WellFormed) {Γ : LftCtx} {Β : LftSet} {σ τ x : Ty}
    (hs : Ty.SrcSeg_m521B σ x) (hw : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Β σ τ) :
    VProf_m521B D Δ x Γ τ :=
  SubtypeTF.vprof_m521B hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _) hs hw h

/-- Round m638B: **the shape facts of a core Subtype-Cons-Variants** — below a set of variants, a
    well-formed constructor application has as many type arguments as the target, pointwise
    compatible, and the target is well formed. -/
theorem Subtype.cons_variants_shape_m638B (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet}
    {T : String} {n : Nat} {τs τs' υs : List Ty} {V' : List (Option (List Ty))}
    (h : Subtype D Δ Γ Α (.cons T n τs υs) (.variants T τs' V'))
    (hw : (Ty.cons T n τs υs).WellFormed D Δ) :
    (Ty.variants T τs' V').WellFormed D Δ ∧ ∃ hlenτ : τs.length = τs'.length,
      ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j] := by
  have hw' := h.wf_fwd hD hw
  obtain ⟨hτs', -⟩ := Ty.WellFormed.variants_inv hw'
  obtain ⟨hτs, -, -⟩ := Ty.WellFormed.cons_iff.mp hw
  have hshape := (h.toCompat hD hw).toShape
  simp only [Ty.shape, Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine ⟨hw', hlenτ, fun j hj => ?_⟩
  refine Compat.ofShape (hτs _ (List.getElem_mem hj)) (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
  have := congrArg (fun l => l[j]?) hshape
  simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (hlenτ ▸ hj)] using this

/-- Round m638B: **Subtype-Cons-Variants from the shape facts** (`BC.Subtype.cons_variants_fields`
    with the target's well-formedness and the type arguments' compatibility in place of a core
    derivation of another source): a constructor application whose fields are below those of the
    constructor's variant is below the set of variants (Subtype-Cons-Variants into the singleton
    set, then Subtype-Variants). -/
theorem Subtype.cons_variants_of_shape_m638B {Γ : LftCtx} {Α : LftSet} {T : String} {n : Nat}
    {τs τs' υs υs₁ : List Ty} {V' : List (Option (List Ty))}
    (hw' : (Ty.variants T τs' V').WellFormed D Δ) (hlenτ : τs.length = τs'.length)
    (hcomp : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlk : Variants.lookup V' n = some υs₁) (hlen : υs.length = υs₁.length)
    (hf : ∀ k (hk : k < υs.length) (hk' : k < υs₁.length), Subtype D Δ Γ Α υs[k] υs₁[k]) :
    Subtype D Δ Γ Α (.cons T n τs υs) (.variants T τs' V') := by
  obtain ⟨-, ⟨T_d, hd, hτlen, hVlen, hflen, hfcompat⟩, -⟩ :=
    Ty.WellFormedL.variants_iff.mp hw'.toL
  have hn : n < V'.length := by
    by_contra hge
    simp [Variants.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlk
  let W : List (Option (List Ty)) := (V'.map fun _ => none).set n (some υs)
  have hWlen : W.length = V'.length := by simp [W]
  have hWn : Variants.lookup W n = some υs := Variants.lookup_set_self (by simpa using hn)
  have hWne : ∀ m, m ≠ n → Variants.lookup W m = none := by
    intro m hm
    rw [Variants.lookup_set_ne hm]
    simp only [Variants.lookup, List.getElem?_map]
    cases V'[m]? with
    | none => rfl
    | some _ => rfl
  have h₁ : Subtype D Δ Γ Α (.cons T n τs υs) (.variants T τs W) :=
    .consVariants rfl rfl hd (hWlen.trans hVlen.symm) hWn hWne
  have h₂ : Subtype D Δ Γ Α (.variants T τs W) (.variants T τs' V') := by
    refine .variants rfl rfl hd hlenτ hτlen.symm hcomp hWlen hVlen.symm
      (fun m hm => ?_) (fun m μs μs' hm => ?_) (fun m μs μs' hm k hk hk' => ?_) rfl
      (fun m μs' hm => ?_) (fun m μs' hm k hk hk' => ?_)
    · by_cases hmn : m = n
      · subst hmn
        rw [hlk]
        simp
      · exact absurd (hWne m hmn) hm
    · obtain ⟨hW, hV⟩ := hm
      by_cases hmn : m = n
      · subst hmn
        rw [hWn] at hW
        rw [hlk] at hV
        cases hW
        cases hV
        exact hlen
      · rw [hWne m hmn] at hW
        cases hW
    · obtain ⟨hW, hV⟩ := hm
      by_cases hmn : m = n
      · subst hmn
        rw [hWn] at hW
        rw [hlk] at hV
        cases hW
        cases hV
        exact hf k hk hk'
      · rw [hWne m hmn] at hW
        cases hW
    · exact (hflen m μs' hm.2).symm
    · exact hfcompat m μs' hm.2 k hk hk'
  exact .trans h₁ h₂

/-! ## The `∅` side's congruent descent as a certificate, and the carry (Lemma G) -/

/-- Proof-only (round m521B): **a congruent descent certificate** — `σ ≤ τ` at `(Γ, Α)` descends
    along the loan path `P` of `σ` to its node `N`, against the target node `t` reached at the
    index `Α'`, by congruences (Subtype-Box, -MutableBorrow, -Tuple, -Cons, -Cons-Adt,
    -Cons-Variants (round m638B), -IfThenElse, -MutableLoan, -SharedLoan; siblings related), source peels (-SharedLoan-Subsumed,
    -MutableLoan-Dead-Left, -SharedLoan-Dead-Left) and target peels (-MutableLoan-Right,
    -SharedLoan-Right, -ReservedLoan-Right, -ReservedBorrow-Right). The outcome (A) of
    `BC.SubtypeTF.coreDesc_m509B`, made explicit (`reports/bc3-wI-m517.md`, I-1). -/
inductive CDC_m521B (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → Ty → Ty → PathElems → Ty → Ty → LftSet → Prop
  | nil {Γ : LftCtx} {Α : LftSet} {σ τ : Ty} : CDC_m521B D Δ Γ Α σ τ [] σ τ Α
  | mlr {Γ : LftCtx} {Α Α' : LftSet} {σ τ' N t : Ty} {P : PathElems} {ρ : Option Lifetime} :
      CDC_m521B D Δ Γ Α σ τ' P N t Α' → CDC_m521B D Δ Γ Α σ (.mutLoan ρ τ') P N t Α'
  | slr {Γ : LftCtx} {Α Α' : LftSet} {σ τ' N t : Ty} {P : PathElems} {β : Option Lifetime} :
      CDC_m521B D Δ Γ (insert β Α) σ τ' P N t Α' → CDC_m521B D Δ Γ Α σ (.shrLoan β τ') P N t Α'
  | resLoanR {Γ : LftCtx} {Α Α' : LftSet} {σ N t : Ty} {P : PathElems} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty} :
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f → Ty.WellFormed D Δ τ_p →
      Ty.WellFormed D Δ τ_c → CDC_m521B D Δ Γ Α σ (.mutLoan β τ_f) P N t Α' →
      CDC_m521B D Δ Γ Α σ (.resLoan α τ_p τ_c β τ_f) P N t Α'
  | resBorrowR {Γ : LftCtx} {Α Α' : LftSet} {σ N t : Ty} {P : PathElems} {α β : Option Lifetime}
      {τ_p τ_f : Ty} :
      CDC_m521B D Δ Γ Α σ (.mutBorrow β τ_f τ_p) P N t Α' → Ty.WellFormed D Δ τ_f →
      CDC_m521B D Δ Γ Α σ (.resBorrow α τ_p β τ_f) P N t Α'
  | box {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty} {P : PathElems} :
      CDC_m521B D Δ Γ Α σ τ P N t Α' → CDC_m521B D Δ Γ Α (.box σ) (.box τ) (.deref :: P) N t Α'
  | mutBorrow {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty} {P : PathElems} {α β : Option Lifetime}
      {τ_p τ'_p : Ty} :
      LftGe Γ α β → SubtypeTF D Δ Γ ∅ τ'_p τ_p → Ty.WellFormed D Δ τ'_p →
      CDC_m521B D Δ Γ (LftSet.filterLe Γ α Α) σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.mutBorrow α τ_p σ) (.mutBorrow β τ'_p τ) (.deref :: P) N t Α'
  | tuple {Γ : LftCtx} {Α Α' : LftSet} {σs τs : List Ty} {i : Nat} {σ τ N t : Ty}
      {P : PathElems} :
      σs[i]? = some σ → τs[i]? = some τ → (hlen : σs.length = τs.length) →
      (∀ j (hj : j < σs.length), SubtypeTF D Δ Γ Α σs[j] τs[j]) →
      CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.tuple σs) (.tuple τs) (.field i :: P) N t Α'
  | cons {Γ : LftCtx} {Α Α' : LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} {k : Nat}
      {σ τ N t : Ty} {P : PathElems} :
      υs[k]? = some σ → υs'[k]? = some τ → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlen : υs.length = υs'.length) →
      (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: P) N t Α'
  | consAdt {Γ : LftCtx} {Α Α' : LftSet} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty} {k : Nat} {σ τ N t : Ty}
      {P : PathElems} :
      τs'.length = T_d.typeVars.length → D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      n < T_d.constructors.length → T_d.ctorExists n = [] → T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] τf[j]) →
      υs[k]? = some σ → τf[k]? = some τ → CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') (.field k :: P) N t Α'
  /-- Round m638B: a constructor application below a set of variants containing its constructor
      (Subtype-Cons-Variants): the target well formed and the type arguments compatible (to
      rebuild the core derivation after a field is replaced,
      `BC.Subtype.cons_variants_of_shape_m638B`), the fields related, the step's own field
      continuing. -/
  | consVariants {Γ : LftCtx} {Α Α' : LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List Ty}
      {V' : List (Option (List Ty))} {k : Nat} {σ τ N t : Ty} {P : PathElems} :
      (Ty.variants T τs' V').WellFormed D Δ → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      Variants.lookup V' n = some υs' → (hlen : υs.length = υs'.length) →
      (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j]) →
      υs[k]? = some σ → υs'[k]? = some τ → CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.cons T n τs υs) (.variants T τs' V') (.field k :: P) N t Α'
  /-- Round m638A: a field of a present variant of a source set of variants
      (Subtype-Variants / -Variants-Adt / -Variants-Cons / -Variants-Struct), the target's node
      `τ₀` (`Ty.VariantsFieldStep_m638`) and the rebuild of the set of variants recorded. -/
  | variants {Γ : LftCtx} {Α Α' : LftSet} {T : String} {τs : List Ty}
      {V : List (Option (List Ty))} {n : Nat} {υs : List Ty} {k : Nat} {σ τ τ₀ N t : Ty}
      {P : PathElems} :
      (Ty.variants T τs V).WellFormed D Δ → SubtypeTF D Δ Γ Α (.variants T τs V) τ →
      Variants.lookup V n = some υs → υs[k]? = some σ → Ty.VariantsFieldStep_m638 D T n k τ τ₀ →
      (∀ σ', SubtypeTF D Δ Γ Α σ' τ₀ →
        SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some (υs.set k σ')))) τ) →
      CDC_m521B D Δ Γ Α σ τ₀ P N t Α' →
      CDC_m521B D Δ Γ Α (.variants T τs V) τ (.field n :: .field k :: P) N t Α'
  | ite0 {Γ : LftCtx} {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ N t : Ty} {P : PathElems} :
      SubtypeTF D Δ Γ Α σ₁ τ₁ → CDC_m521B D Δ Γ Α σ₀ τ₀ P N t Α' →
      CDC_m521B D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 0 :: P) N t Α'
  | ite1 {Γ : LftCtx} {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ N t : Ty} {P : PathElems} :
      SubtypeTF D Δ Γ Α σ₀ τ₀ → CDC_m521B D Δ Γ Α σ₁ τ₁ P N t Α' →
      CDC_m521B D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 1 :: P) N t Α'
  | mutLoan {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty} {P : PathElems} {α β : Option Lifetime} :
      LftLe Γ α β → CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.mutLoan α σ) (.mutLoan β τ) (.loan :: P) N t Α'
  | shrLoan {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty} {P : PathElems} {α β : Option Lifetime} :
      LftLe Γ α β → CDC_m521B D Δ Γ (insert β Α) σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.shrLoan α σ) (.shrLoan β τ) (.loan :: P) N t Α'
  | subsumed {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty} {P : PathElems} {α β : Option Lifetime} :
      β ∈ Α → LftLe Γ α β → CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.shrLoan α σ) τ (.loan :: P) N t Α'
  | mutDeadLeft {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty} {P : PathElems} {α : Option Lifetime} :
      LftDead Γ α → CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.mutLoan α σ) τ (.loan :: P) N t Α'
  | shrDeadLeft {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty} {P : PathElems} {α : Option Lifetime} :
      LftDead Γ α → CDC_m521B D Δ Γ Α σ τ P N t Α' →
      CDC_m521B D Δ Γ Α (.shrLoan α σ) τ (.loan :: P) N t Α'

/-- A congruence decomposition (`BC.LoanCongrFP`, e.g. Subtype-Refl's) is a certificate. -/
theorem CDC_m521B.ofLoanCongr {Γ : LftCtx} {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') : CDC_m521B D Δ Γ Α σ τ P u t Α' := by
  induction h with
  | nil _ => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow hge hp hwp _ ih => exact .mutBorrow hge hp hwp ih
  | tuple hσ hτ hlen hall _ ih => exact .tuple hσ hτ hlen hall ih
  | cons hσ hτ hlenτ hcomp hlen hall hwf _ ih => exact .cons hσ hτ hlenτ hcomp hlen hall hwf ih
  | variants hwf hfull hl hl' hk hk' hreb _ ih =>
      exact .variants hwf hfull hl hk (.inl ⟨_, _, _, rfl, hl', hk'⟩) hreb ih
  | mutLoan hle _ ih => exact .mutLoan hle ih
  | shrLoan hle _ ih => exact .shrLoan hle ih
  | ite0 h₁ _ ih => exact .ite0 h₁ ih
  | ite1 h₀ _ ih => exact .ite1 h₀ ih

/-- Proof-only (round m521B): **the value side at a position** — the source is a segment whose
    node has a value profile against the target, in the context `Γ`. -/
def VH_m521B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (σ τ : Ty) : Prop :=
  ∃ x, Ty.SrcSeg_m521B σ x ∧ VProf_m521B D Δ x Γ τ

namespace VH_m521B

/-- At a non-loan source against a non-layer target the value side is a derivation. -/
theorem sub {Γ : LftCtx} {σ τ : Ty} (h : VH_m521B D Δ Γ σ τ) (hσ : σ.NoLoanHead_m521B)
    (hτ : τ.NotLayer_m521B) : ∃ Β, SubtypeTF D Δ Γ Β σ τ := by
  obtain ⟨x, hs, hv⟩ := h
  cases hs.eq_of_noLoan hσ
  cases hv with
  | base _ hs' => exact ⟨_, hs'⟩
  | mlr => exact hτ.elim
  | rf => exact hτ.elim
  | slr => exact hτ.elim
  | resLoanR => exact hτ.elim
  | resBorrowR => exact hτ.elim

/-- A derivation of a segment source is a value side. -/
theorem of_sub (hD : D.WellFormed) {Γ : LftCtx} {Β : LftSet} {σ τ : Ty}
    (h : SubtypeTF D Δ Γ Β σ τ) (hw : σ.WellFormed D Δ) (hs : ∃ x, Ty.SrcSeg_m521B σ x) :
    VH_m521B D Δ Γ σ τ := by
  obtain ⟨x, hs⟩ := hs
  exact ⟨x, hs, SubtypeTF.vprof'_m521B hD hs hw h⟩

end VH_m521B

/-! ### Inversions of a trans-free derivation between two structural heads -/

section inv
variable {Γ : LftCtx} {Β : LftSet}

theorem SubtypeTF.box_inv_m521B {σ τ : Ty} (h : SubtypeTF D Δ Γ Β (.box σ) (.box τ)) :
    σ = τ ∨ SubtypeTF D Δ Γ Β σ τ := by
  generalize hs : Ty.box σ = s at h
  generalize ht : Ty.box τ = t at h
  cases h with
  | refl he =>
      subst hs ht
      injection he with e
      exact .inl e
  | box h0 h1 hc =>
      subst h0 h1
      injection hs with e0
      injection ht with e1
      subst e0 e1
      exact .inr hc
  | _ => subst_vars; contradiction

theorem SubtypeTF.mutBorrow_inv_m521B {α β : Option Lifetime} {p c p' c' : Ty}
    (h : SubtypeTF D Δ Γ Β (.mutBorrow α p c) (.mutBorrow β p' c')) :
    Ty.mutBorrow (α : Option LftVar) p c = .mutBorrow β p' c' ∨
      SubtypeTF D Δ Γ (LftSet.filterLe Γ α Β) c c' ∨
      (LftDead Γ β ∧ Forgettable D Δ Γ Β false (.mutBorrow α p c) ∧ Compat D p' c' ∧
        Compat D (.mutBorrow α p c) (.mutBorrow β p' c')) := by
  generalize hs : Ty.mutBorrow (α : Option LftVar) p c = s at h
  generalize ht : Ty.mutBorrow (β : Option LftVar) p' c' = t at h
  cases h with
  | refl he =>
      subst hs ht
      exact .inl he
  | mutBorrow h0 h1 _ _ hc _ =>
      subst h0 h1
      injection hs with e0 e1 e2
      injection ht with f0 f1 f2
      simp only [LftVar.monadLift_inj] at e0 f0
      subst e0 e1 e2 f0 f1 f2
      exact .inr (.inl hc)
  | mutBorrowDeadRight h1 hd hf hpc hcp =>
      subst h1 hs
      injection ht with f0 f1 f2
      simp only [LftVar.monadLift_inj] at f0
      subst f0 f1 f2
      exact .inr (.inr ⟨hd, hf, hpc, hcp⟩)
  | _ => subst_vars; contradiction

theorem SubtypeTF.tuple_inv_m521B {σs τs : List Ty}
    (h : SubtypeTF D Δ Γ Β (.tuple σs) (.tuple τs)) :
    σs = τs ∨ ∃ hlen : σs.length = τs.length,
      ∀ j (hj : j < σs.length), SubtypeTF D Δ Γ Β σs[j] τs[j] := by
  generalize hs : Ty.tuple σs = s at h
  generalize ht : Ty.tuple τs = t at h
  cases h with
  | refl he =>
      subst hs ht
      injection he with e
      exact .inl e
  | tuple h0 h1 hlen hall =>
      subst h0 h1
      injection hs with e0
      injection ht with e1
      subst e0 e1
      exact .inr ⟨hlen, hall⟩
  | _ => subst_vars; contradiction

theorem SubtypeTF.cons_inv_m521B {T T' : String} {n n' : Nat} {τs τs' υs υs' : List Ty}
    (h : SubtypeTF D Δ Γ Β (.cons T n τs υs) (.cons T' n' τs' υs')) :
    Ty.cons T n τs υs = .cons T' n' τs' υs' ∨ ∃ hlen : υs.length = υs'.length,
      ∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Β υs[j] υs'[j] := by
  generalize hs : Ty.cons T n τs υs = s at h
  generalize ht : Ty.cons T' n' τs' υs' = t at h
  cases h with
  | refl he =>
      subst hs ht
      exact .inl he
  | cons h0 h1 _ _ hlen hall =>
      subst h0 h1
      injection hs with e0 e1 e2 e3
      injection ht with f0 f1 f2 f3
      subst e0 e1 e2 e3 f0 f1 f2 f3
      exact .inr ⟨hlen, hall⟩
  | _ => subst_vars; contradiction

theorem SubtypeTF.consAdt_inv_m521B {T T' : String} {n : Nat} {τs υs τs' : List Ty}
    {αs' : List (Option Lifetime)}
    (h : SubtypeTF D Δ Γ Β (.cons T n τs υs) (.adt T' (αs'.map LftVar.ofOpt) τs')) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hlen : υs.length = (T_d.fieldTypes n αs' τs').length,
      ∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Β υs[j] (T_d.fieldTypes n αs' τs')[j] := by
  generalize hs : Ty.cons T n τs υs = s at h
  generalize ht : Ty.adt T' (αs'.map LftVar.ofOpt) τs' = t at h
  cases h with
  | refl he =>
      subst hs ht
      cases he
  | consAdt _ h0 h1 hT _ _ _ _ _ _ hf hlenυ hall =>
      subst h0 h1
      injection hs with e0 e1 e2 e3
      injection ht with f0 f1 f2
      simp only [LftVar.map_ofOpt_inj] at f1
      subst e0 e1 e2 e3 f1 f2 hf
      exact ⟨_, hT, hlenυ, hall⟩
  | _ => subst_vars; contradiction

/-- Round m638B: inversion of a trans-free derivation of a constructor application below a set of
    variants (only Subtype-Cons-Variants applies): the variant of the constructor is present, and
    the fields are related. -/
theorem SubtypeTF.consVariants_inv_m521B {T T' : String} {n : Nat} {τs υs τs' : List Ty}
    {V' : List (Option (List Ty))}
    (h : SubtypeTF D Δ Γ Β (.cons T n τs υs) (.variants T' τs' V')) :
    ∃ υs', Variants.lookup V' n = some υs' ∧ ∃ hlen : υs.length = υs'.length,
      ∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Β υs[j] υs'[j] := by
  generalize hs : Ty.cons T n τs υs = s at h
  generalize ht : Ty.variants T' τs' V' = t at h
  cases h with
  | refl he =>
      subst hs ht
      cases he
  | consVariants h0 h1 _ hlk hlenυ hall =>
      subst h0 h1
      injection hs with e0 e1 e2 e3
      injection ht with f0 f1 f2
      subst e0 e1 e2 e3 f0 f1 f2
      exact ⟨_, hlk, hlenυ, hall⟩
  | _ => subst_vars; contradiction

theorem SubtypeTF.ite_inv_m521B {s s' : SymbolicId} {σ₀ σ₁ τ₀ τ₁ : Ty}
    (h : SubtypeTF D Δ Γ Β (.ifThenElse s σ₀ σ₁) (.ifThenElse s' τ₀ τ₁)) :
    Ty.ifThenElse s σ₀ σ₁ = .ifThenElse s' τ₀ τ₁ ∨
      (SubtypeTF D Δ Γ Β σ₀ τ₀ ∧ SubtypeTF D Δ Γ Β σ₁ τ₁) := by
  generalize hs : Ty.ifThenElse s σ₀ σ₁ = x at h
  generalize ht : Ty.ifThenElse s' τ₀ τ₁ = y at h
  cases h with
  | refl he =>
      subst hs ht
      exact .inl he
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      injection hs with e0 e1 e2
      injection ht with f0 f1 f2
      subst e0 e1 e2 f0 f1 f2
      exact .inr ⟨hc₀, hc₁⟩
  | _ => subst_vars; contradiction

end inv

/-- **Lemma G (round m521B, `reports/bc3-wI-m517.md` I-2): the carry along a congruent `∅`
    descent.** Follow the certificate `h` (the `∅` side: siblings, source loans and the order in
    which the target layers are consumed), in any weaker context `Γ'` at any retargeted index
    `Α₁`; at each mutable-loan layer the value profile decides: Subtype-MutableLoan-Right /
    congruence as the certificate says, or RightForget (with the node's forgettability, inert
    inside; a paired source loan then peels Dead-Left in the killed context) — the switch of
    m517I's case (i). At each structural node the value side's own rule is inverted (congruence,
    Subtype-Refl, or Dead-Right at a mutable borrow, index-free); at the node, `hnode`. -/
theorem CDC_m521B.carry (hD : D.WellFormed) {Γ : LftCtx} {Α Α' : LftSet} {σ τ N t : Ty}
    {P : PathElems} (h : CDC_m521B D Δ Γ Α σ τ P N t Α') :
    ∀ {u σ' : Ty} {Γ' : LftCtx} {Α₁ : LftSet}, Ty.LoanReplaceFP σ P N u σ' →
      σ'.WellFormed D Δ → (∃ x, Ty.SrcSeg_m521B u x) → Ctx.Le Γ Γ' → AlphaRetarget Γ' Α Α₁ →
      VH_m521B D Δ Γ' σ' τ →
      (∀ {Γ'' : LftCtx} {Α'' : LftSet}, Ctx.Le Γ Γ'' → AlphaRetarget Γ'' Α' Α'' →
        VH_m521B D Δ Γ'' u t → SubtypeTF D Δ Γ'' Α'' u t) →
      SubtypeTF D Δ Γ' Α₁ σ' τ := by
  induction h with
  | nil =>
      intro u σ' Γ' Α₁ hrep _ _ hΓ hr hvh hnode
      cases hrep
      exact hnode hΓ hr hvh
  | @mlr Α Α' σ τ' N t P ρ _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      obtain ⟨x, hs, hv⟩ := hvh
      cases hv with
      | base hn => exact hn.elim
      | mlr hv' => exact .mutLoanRight rfl rfl (ih hrep hw hu hΓ hr ⟨x, hs, hv'⟩ hnode)
      | rf hfx hv' =>
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hv'
          exact .mutLoanRightForget rfl rfl
            (ih hrep hw hu (hΓ.trans (Ctx.Le.kill_self Γ' ρ)) (hr.kill ρ) ⟨x, hs, hv'⟩ hnode)
            (hs.forg_up hw hfx)
  | slr _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      obtain ⟨x, hs, hv⟩ := hvh
      cases hv with
      | base hn => exact hn.elim
      | slr hv' =>
          exact .shrLoanRight rfl rfl
            (ih hrep hw hu hΓ (hr.insert_le LftLe.refl) ⟨x, hs, hv'⟩ hnode)
  | resLoanR hd hc₁ hc₂ hw₁ hw₂ _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      obtain ⟨x, hs, hv⟩ := hvh
      cases hv with
      | base hn => exact hn.elim
      | resLoanR _ _ _ _ _ hv' =>
          exact .resLoanRight rfl (hΓ.lftDead hd) hc₁ hc₂
            (ih hrep hw hu hΓ hr ⟨x, hs, hv'⟩ hnode) hw₁ hw₂
  | resBorrowR _ hwτ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      obtain ⟨x, hs, hv⟩ := hvh
      cases hv with
      | base hn => exact hn.elim
      | resBorrowR hs' _ =>
          exact .resBorrowRight rfl (ih hrep hw hu hΓ hr ⟨x, hs, .base trivial hs'⟩ hnode) hwτ
  | box _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | box hrep₀ =>
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hw₀ := Ty.WellFormed.box_iff.mp hw
          rcases hsub.box_inv_m521B with he | hc'
          · exact .refl (by rw [he])
          · exact .box rfl rfl (ih hrep₀ hw₀ hu hΓ hr
              (.of_sub hD hc' hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode)
  | @mutBorrow Α Α' σ τ N t P α β τ_p τ'_p hge hp hwp _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | mutBorrow hrep₀ =>
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hw₀ := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
          rcases hsub.mutBorrow_inv_m521B with he | hc' | ⟨hd, hf, hpc, hcp⟩
          · exact .refl he
          · exact .mutBorrow rfl rfl (hΓ.lftLe hge) (hp.mono hΓ)
              (ih hrep₀ hw₀ hu hΓ (AlphaRetarget.filterLe_ctxLe hΓ hr)
                (.of_sub hD hc' hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode) hwp
          · exact .mutBorrowDeadRight rfl hd (Forgettable.mutBorrowIdx_m509B hD hw hf) hpc hcp
  | @tuple Α Α' σs τs i σ τ N t P hσi hτi hlen hall _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | @tuple _ _ σ₀ σ₀' _ _ _ hg hrep₀ =>
          rw [hσi] at hg
          cases hg
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hi : i < σs.length := (List.getElem?_eq_some_iff.mp hσi).1
          have hw₀ : σ₀'.WellFormed D Δ := Ty.WellFormed.tuple_iff.mp hw _
            (List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩)
          have hτi' : τs[i]'(hlen ▸ hi) = τ := (List.getElem?_eq_some_iff.mp hτi).2
          rcases hsub.tuple_inv_m521B with he | ⟨_, hall'⟩
          · exact .refl (by rw [he])
          · have hc' := hall' i (by simpa using hi)
            simp only [List.getElem_set_self] at hc'
            rw [hτi'] at hc'
            have hci := ih hrep₀ hw₀ hu hΓ hr
              (.of_sub hD hc' hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode
            refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              rw [hτi']
              exact hci
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact ((hall j (by simpa using hj)).mono hΓ).retarget_alpha hr
  | @cons Α Α' T n τs τs' υs υs' k σ τ N t P hσk hτk hlenτ hcomp hlen hall hwf _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | @cons _ _ _ _ _ σ₀ σ₀' _ _ _ hg hrep₀ =>
          rw [hσk] at hg
          cases hg
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hσk).1
          have hw₀ : σ₀'.WellFormed D Δ := (Ty.WellFormed.cons_iff.mp hw).2.2 _
            (List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩)
          have hτk' : υs'[k]'(hlen ▸ hk) = τ := (List.getElem?_eq_some_iff.mp hτk).2
          rcases hsub.cons_inv_m521B with he | ⟨_, hall'⟩
          · exact .refl he
          · have hc' := hall' k (by simpa using hk)
            simp only [List.getElem_set_self] at hc'
            rw [hτk'] at hc'
            have hci := ih hrep₀ hw₀ hu hΓ hr
              (.of_sub hD hc' hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode
            refine .cons rfl rfl hlenτ hcomp (by simpa using hlen) (fun j hj => ?_) hwf
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              rw [hτk']
              exact hci
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact ((hall j (by simpa using hj)).mono hΓ).retarget_alpha hr
  | @consAdt Α Α' T T_d n αs' τs τs' υs τf k σ τ N t P hlenTV hT hl hlenτ hcomp hwf hnc hex hf
      hlenυ hall hσk hτk _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | @cons _ _ _ _ _ σ₀ σ₀' _ _ _ hg hrep₀ =>
          rw [hσk] at hg
          cases hg
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hσk).1
          have hw₀ : σ₀'.WellFormed D Δ := (Ty.WellFormed.cons_iff.mp hw).2.2 _
            (List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩)
          have hτk' : τf[k]'(hlenυ ▸ hk) = τ := (List.getElem?_eq_some_iff.mp hτk).2
          obtain ⟨T_d', hT', _, hall'⟩ := hsub.consAdt_inv_m521B
          cases hT.unique hT'
          subst hf
          have hc' := hall' k (by simpa using hk)
          simp only [List.getElem_set_self] at hc'
          rw [hτk'] at hc'
          have hci := ih hrep₀ hw₀ hu hΓ hr
            (.of_sub hD hc' hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode
          refine .consAdt hlenTV rfl rfl hT hl hlenτ hcomp hwf hnc hex rfl (by simpa using hlenυ)
            fun j hj => ?_
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            rw [hτk']
            exact hci
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact ((hall j (by simpa using hj)).mono hΓ).retarget_alpha hr
  | @consVariants Α Α' T n τs τs' υs υs' V' k σ τ N t P hwv hlenτ hcomp hlk hlen hall hσk hτk _
      ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | @cons _ _ _ _ _ σ₀ σ₀' _ _ _ hg hrep₀ =>
          rw [hσk] at hg
          cases hg
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hσk).1
          have hw₀ : σ₀'.WellFormed D Δ := (Ty.WellFormed.cons_iff.mp hw).2.2 _
            (List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩)
          have hτk' : υs'[k]'(hlen ▸ hk) = τ := (List.getElem?_eq_some_iff.mp hτk).2
          obtain ⟨υs₁, hlk₁, _, hall'⟩ := hsub.consVariants_inv_m521B
          rw [hlk] at hlk₁
          cases hlk₁
          have hc' := hall' k (by simpa using hk)
          simp only [List.getElem_set_self] at hc'
          rw [hτk'] at hc'
          have hci := ih hrep₀ hw₀ hu hΓ hr
            (.of_sub hD hc' hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode
          have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
              SubtypeTF D Δ Γ' Α₁ (υs.set k σ₀')[j] υs'[j] := by
            intro j hj hj'
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              rw [hτk']
              exact hci
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact ((hall j (by simpa using hj)).mono hΓ).retarget_alpha hr
          have hlen' : (υs.set k σ₀').length = υs'.length := by simpa using hlen
          exact .consVariants rfl rfl
            (Subtype.cons_variants_of_shape_m638B hwv hlenτ hcomp hlk hlen'
              fun j hj hj' => (hfld j hj hj').toSubtype)
            hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj)
  | @variants Α Α' T τs V n υs k σ τ τ₀ N t P hwf₀ hfull hl hk hstep _ _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | variants hl₀ hk₀ hrep₀ =>
          rw [hl] at hl₀
          cases hl₀
          rw [hk] at hk₀
          cases hk₀
          rename_i σ₀'
          have hkl : k < υs.length := (List.getElem?_eq_some_iff.mp hk).1
          have hnV : n < V.length := Variants.lt_length_of_lookup hl
          have hl₁ : Variants.lookup (V.set n (some (υs.set k σ₀'))) n = some (υs.set k σ₀') :=
            Variants.lookup_set_self hnV
          have hk₁ : (υs.set k σ₀')[k]? = some σ₀' :=
            List.getElem?_set_self hkl
          have hnl : τ.NotLayer_m521B := by
            rcases BC.Ty.VariantsFieldStep_m638.str hstep with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
            · trivial
            · trivial
            · trivial
          obtain ⟨Β, hsub⟩ := hvh.sub trivial hnl
          obtain ⟨τ₀', hc', -, hstep', -⟩ :=
            SubtypeTF.variants_fieldStep_m638 hD hw hsub (BC.Ty.VariantsFieldStep_m638.str hstep) hl₁ hk₁
          obtain rfl := BC.Ty.VariantsFieldStep_m638.det hstep' hstep
          have hw₀ : σ₀'.WellFormed D Δ := by
            have hkl' : k < (υs.set k σ₀').length := by simpa using hkl
            have := (Ty.WellFormed.variants_inv hw).2 _ _ hl₁ k hkl'
            simpa using this
          have hci := ih hrep₀ hw₀ hu hΓ hr
            (.of_sub hD hc' hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode
          obtain ⟨τ₀'', -, -, hstep'', hreb'⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf₀
            ((hfull.mono hΓ).retarget_alpha hr) (BC.Ty.VariantsFieldStep_m638.str hstep) hl hk
          obtain rfl := BC.Ty.VariantsFieldStep_m638.det hstep'' hstep
          exact hreb' σ₀' hci
  | ite0 hother _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | ite0 hrep₀ =>
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hw₀ := (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
          rcases hsub.ite_inv_m521B with he | ⟨hc₀, -⟩
          · exact .refl he
          · exact .ifThenElse rfl rfl (ih hrep₀ hw₀ hu hΓ hr
              (.of_sub hD hc₀ hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode)
              ((hother.mono hΓ).retarget_alpha hr)
  | ite1 hother _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | ite1 hrep₀ =>
          obtain ⟨Β, hsub⟩ := hvh.sub trivial trivial
          have hw₀ := (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
          rcases hsub.ite_inv_m521B with he | ⟨-, hc₁⟩
          · exact .refl he
          · exact .ifThenElse rfl rfl ((hother.mono hΓ).retarget_alpha hr)
              (ih hrep₀ hw₀ hu hΓ hr
                (.of_sub hD hc₁ hw₀ (Ty.SrcSeg_m521B.of_replace hrep₀ hu)) hnode)
  | @mutLoan Α Α' σ τ N t P α β hle _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | mutLoan hrep₀ =>
          obtain ⟨x, hs, hv⟩ := hvh
          have hs₀ := hs.mutLoan_inv
          have hw₀ := (Ty.WellFormed.mutLoan_iff.mp hw).1
          cases hv with
          | base hn => exact hn.elim
          | mlr hv' =>
              exact .mutLoan rfl rfl (hΓ.lftLe hle) (ih hrep₀ hw₀ hu hΓ hr ⟨x, hs₀, hv'⟩ hnode)
          | rf hfx hv' =>
              simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hv'
              have hk := ih hrep₀ hw₀ hu (hΓ.trans (Ctx.Le.kill_self Γ' β)) (hr.kill β)
                ⟨x, hs₀, hv'⟩ hnode
              exact .mutLoanRightForget rfl rfl
                (.mutLoanDeadLeft rfl rfl
                  (LftDead.of_le_kill ((hΓ.lftLe hle).kill_mono β)) hk) (hs.forg_up hw hfx)
  | @shrLoan Α Α' σ τ N t P α β hle _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | shrLoan hrep₀ =>
          obtain ⟨x, hs, hv⟩ := hvh
          have hs₀ := hs.shrLoan_inv
          have hw₀ := (Ty.WellFormed.shrLoan_iff.mp hw).1
          cases hv with
          | base hn => exact hn.elim
          | slr hv' =>
              exact .shrLoan rfl rfl (hΓ.lftLe hle)
                (ih hrep₀ hw₀ hu hΓ (hr.insert_le LftLe.refl) ⟨x, hs₀, hv'⟩ hnode)
  | @subsumed Α Α' σ τ N t P α β hβ hle _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | shrLoan hrep₀ =>
          obtain ⟨x, hs, hv⟩ := hvh
          have hk := ih hrep₀ (Ty.WellFormed.shrLoan_iff.mp hw).1 hu hΓ hr ⟨x, hs.shrLoan_inv, hv⟩
            hnode
          rcases hr _ hβ with hd | ⟨γ, hγ, hβγ⟩
          · exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hd (hΓ.lftLe hle)) hk
          · exact .shrLoanSubsumed rfl rfl hγ (LftLe.trans (hΓ.lftLe hle) hβγ) hk
  | mutDeadLeft hd _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | mutLoan hrep₀ =>
          obtain ⟨x, hs, hv⟩ := hvh
          exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hd)
            (ih hrep₀ (Ty.WellFormed.mutLoan_iff.mp hw).1 hu hΓ hr ⟨x, hs.mutLoan_inv, hv⟩ hnode)
  | shrDeadLeft hd _ ih =>
      intro u σ' Γ' Α₁ hrep hw hu hΓ hr hvh hnode
      cases hrep with
      | shrLoan hrep₀ =>
          obtain ⟨x, hs, hv⟩ := hvh
          exact .shrLoanDeadLeft rfl rfl (hΓ.lftDead hd)
            (ih hrep₀ (Ty.WellFormed.shrLoan_iff.mp hw).1 hu hΓ hr ⟨x, hs.shrLoan_inv, hv⟩ hnode)

end BorrowCheck.BC

end
