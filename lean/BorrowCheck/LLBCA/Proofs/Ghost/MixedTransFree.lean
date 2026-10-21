/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFree — the transitivity-free form of the mixed
  subtyping `⊢_G` (`SubtypeMixed`) and its cut elimination.

  `SubtypeMixedTF` mirrors BC's `SubtypeTF` (`BC/Proofs/TransFree.lean`) over an LLBCα
  lifetime context `Γ` and a fixed set `G`: its lifetime premises are read in `Γ`, its
  leaves are the members of the mixed family at the same `G` (`SharedSubtypeMixed`,
  `ForgettableMixed`, the core `SubtypeMixed` of the focused reserved-loan activation), and
  its function-pointer leaf is BC's subtyping in `kill(Γ, G)`, as `SubtypeMixed-FnPtr`.
  Cut elimination is the pair

    * `SubtypeMixedTF.toSubtypeMixed` : `SubtypeMixedTF … → SubtypeMixed …`   (soundness)
    * `SubtypeMixed.toTransFree`      : well-formed `SubtypeMixed … → SubtypeMixedTF …`

  ported from BC's proof (finite height certificates and a focused lexicographic cut).
  Weakenings of the context are pairs `MLe G Γ Γ'` (`Γ ≤ Γ'` and `kill(Γ, G) ≤ kill(Γ', G)`),
  as in `SubtypeMixed.mono`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForget
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixed SharedSubtypeMixedV
  ForgettableMixed)

/-- The weakening of an LLBCα lifetime context read by `⊢_G`: `Γ ≤ Γ'` for the lifetime
    skeleton, `kill(Γ, G) ≤ kill(Γ', G)` for the function-pointer leaves. -/
def MLe (G : Finset Lifetime) (Γ Γ' : LLBCA.LftCtx) : Prop :=
  Ctx.Le Γ.toLftCtx Γ'.toLftCtx ∧ Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G)

theorem MLe.refl {G : Finset Lifetime} (Γ : LLBCA.LftCtx) : MLe G Γ Γ :=
  ⟨Ctx.Le.refl _, Ctx.Le.refl _⟩

theorem MLe.trans {G : Finset Lifetime} {Γ Γ' Γ'' : LLBCA.LftCtx}
    (h : MLe G Γ Γ') (h' : MLe G Γ' Γ'') : MLe G Γ Γ'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem MLe.kill_self {G : Finset Lifetime} (Γ : LLBCA.LftCtx) (γ : Option Lifetime) :
    MLe G Γ (Γ.kill γ) :=
  ⟨Ctx.Le.kill_self _ γ, (Ctx.Le.kill_self _ γ).killSet G⟩

theorem MLe.kill {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx} (h : MLe G Γ Γ')
    (γ : Option Lifetime) : MLe G (Γ.kill γ) (Γ'.kill γ) :=
  ⟨h.1.kill γ, h.2.killSet_kill_both γ⟩

theorem MLe.kill_le {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {α β : Option Lifetime}
    (h : LftLe Γ.toLftCtx β α) : MLe G (Γ.kill β) (Γ.kill α) :=
  ⟨Ctx.Le.kill_le h, (Ctx.Le.kill_le h).killSet G⟩

theorem MLe.kill_dead {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {β : Option Lifetime}
    (h : LftDead Γ.toLftCtx β) : MLe G (Γ.kill β) Γ :=
  ⟨Ctx.Le.kill_dead h, (Ctx.Le.kill_dead h).killSet G⟩

theorem MLe.lftLe {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx} (h : MLe G Γ Γ')
    {α β : Option Lifetime} (hle : LftLe Γ.toLftCtx α β) : LftLe Γ'.toLftCtx α β :=
  h.1.lftLe hle

theorem MLe.lftDead {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx} (h : MLe G Γ Γ')
    {α : Option Lifetime} (hd : LftDead Γ.toLftCtx α) : LftDead Γ'.toLftCtx α :=
  h.1.lftDead hd

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedV.toShape {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeMixedV D Δ Γ G ε p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.pkill.toShape
  | contravariant h => exact h.pkill.toShape.symm
  | invariant h _ => exact h.pkill.toShape

/-- A reservation guard survives strengthening its promise (mixed `Forgettable.guardPre`). -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.guardPre {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx}
    {p p' e : Value} (hg : ForgettableMixed D Δ Γ G ε ∅ false (.mutBorrow none p' e))
    (hp : SubtypeMixed D Δ Γ G ε ∅ p' p) :
    ForgettableMixed D Δ Γ G ε ∅ false (.mutBorrow none p e) := by
  cases hg with
  | mutBorrow he hs hf =>
      injection he
      subst_free
      rw [LLBCA.LftCtx.kill_none] at hs
      exact .mutBorrow (β := none) rfl (by rw [LLBCA.LftCtx.kill_none]; exact .transRule hs hp) hf
  | _ => rename_i he; cases he

/-- Every polarity is related to itself by the transport of polarities at a fixed `G`
    (the protection context is kept). -/
theorem _root_.BorrowCheck.LLBCA.Polarity.TransRel.refl (G : Finset Lifetime)
    (ε : LLBCA.Polarity) : LLBCA.Polarity.TransRel G G ε ε := by
  cases ε with
  | circ => rfl
  | pos Γ_b =>
      exact ⟨Γ_b, rfl, LLBCA.ProtT.refl_sub (subset_refl _), subset_refl _, LLBCA.AnchorT.refl _⟩
  | pm Γ_b =>
      exact ⟨Γ_b, rfl, LLBCA.ProtT.refl_sub (subset_refl _), subset_refl _, LLBCA.AnchorT.refl _⟩
  | neg Γ_b => exact ⟨Γ_b, rfl, LLBCA.ProtT.refl_sub (subset_refl _), LLBCA.AnchorT.refl _⟩

theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.monoM {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ Γ' : LLBCA.LftCtx} {Α : LftSet} {τ τ' : Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') (hΓ : MLe G Γ Γ') : SubtypeMixed D Δ Γ' G ε Α τ τ' :=
  h.transport_pol hΓ.1 hΓ.2 (LLBCA.AlphaRetargetIn.refl _ _) (.refl G ε)

theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.monoM {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ Γ' : LLBCA.LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside τ) (hΓ : MLe G Γ Γ') :
    ForgettableMixed D Δ Γ' G ε Α inside τ :=
  h.transport_pol hΓ.1 hΓ.2 (LLBCA.AlphaRetargetIn.refl _ _) (.refl G ε)

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.monoM {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ Γ' : LLBCA.LftCtx} {τ τ' : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (hΓ : MLe G Γ Γ') :
    SharedSubtypeMixed D Δ Γ' G ε τ τ' :=
  h.transport_pol hΓ.1 hΓ.2 (.refl G ε)

/-- Proof-only (PMTF-4, H2 of `reports/pn-fallout.md`): the forgettability premise of the
    trans-free `Subtype-Bot` and `Subtype-MutableLoan-Right` steps `τ ≤ v₁`. Either the mixed
    forgettability of the source `τ` (always the case at `∘`), or, at `ε ≠ ∘`, *evidence*: the
    whole step `τ ≤ v₁` at `ε` and a type `b` above `τ` that is forgettable at `ε`. The backward
    transport of `⊢^ε ≤ ⊥` along `⊢^ε ≤` is not available at `ε ≠ ∘` (for an ADT unfolded by
    `ForgettableMixed-Struct` it needs the field substitution at `ε`, H1), so the cut keeps the
    evidence instead; consumers read it at `∘` (`ForgetEvidence.toCirc`). -/
def ForgetEvidence (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (G : Finset Lifetime)
    (ε : LLBCA.Polarity) (Α : LftSet) (ins : Bool) (τ v₁ : Value) : Prop :=
  ForgettableMixed D Δ Γ G ε Α ins τ ∨
    (ε ≠ .circ ∧ SubtypeMixed D Δ Γ G ε Α τ v₁ ∧
      ∃ b, SubtypeMixed D Δ Γ G ε Α τ b ∧ ForgettableMixed D Δ Γ G ε Α ins b)

/-- At `∘` the evidence is the forgettability itself. -/
theorem ForgetEvidence.circ {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {Α : LftSet} {ins : Bool} {τ v₁ : Value}
    (h : ForgetEvidence D Δ Γ G .circ Α ins τ v₁) : ForgettableMixed D Δ Γ G .circ Α ins τ :=
  h.resolve_right fun h => h.1 rfl

/-- Weakening of the evidence. -/
theorem ForgetEvidence.monoM {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {ins : Bool} {τ v₁ : Value}
    (h : ForgetEvidence D Δ Γ G ε Α ins τ v₁) (hΓ : MLe G Γ Γ') :
    ForgetEvidence D Δ Γ' G ε Α ins τ v₁ := by
  rcases h with hf | ⟨hε, hs, b, hb, hf⟩
  · exact Or.inl (hf.monoM hΓ)
  · exact Or.inr ⟨hε, hs.monoM hΓ, b, hb.monoM hΓ, hf.monoM hΓ⟩

/-- The evidence along a step on the right. -/
theorem ForgetEvidence.trans_right {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {ins : Bool} {τ v₁ v₂ : Value}
    (h : ForgetEvidence D Δ Γ G ε Α ins τ v₁) (h₁₂ : SubtypeMixed D Δ Γ G ε Α v₁ v₂) :
    ForgetEvidence D Δ Γ G ε Α ins τ v₂ := by
  rcases h with hf | ⟨hε, hs, b, hb, hf⟩
  · exact Or.inl hf
  · exact Or.inr ⟨hε, hs.transRule h₁₂, b, hb, hf⟩

/-- Retargeting the enclosing shared-loan set of the evidence. -/
theorem ForgetEvidence.change_alpha {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α Α' : LftSet} {ins : Bool} {τ v₁ : Value}
    (h : ForgetEvidence D Δ Γ G ε Α ins τ v₁) (hΑ : LLBCA.AlphaRetargetIn Γ.toLftCtx Α Α') :
    ForgetEvidence D Δ Γ G ε Α' ins τ v₁ := by
  rcases h with hf | ⟨hε, hs, b, hb, hf⟩
  · exact Or.inl (hf.change_alpha fun β hβ => Or.inr (hΑ β hβ))
  · exact Or.inr ⟨hε, hs.retarget_alpha_pol hΑ, b, hb.retarget_alpha_pol hΑ,
      hf.change_alpha fun β hβ => Or.inr (hΑ β hβ)⟩

/-- The evidence along a step on the left, at `ε ≠ ∘` (`hsound`: the step it guards). -/
theorem ForgetEvidence.of_left {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {ins : Bool} {τ₀ τ v₁ : Value}
    (hε : ε ≠ .circ) (h₀ : SubtypeMixed D Δ Γ G ε Α τ₀ τ)
    (hsound : SubtypeMixed D Δ Γ G ε Α τ v₁) (h : ForgetEvidence D Δ Γ G ε Α ins τ v₁) :
    ForgetEvidence D Δ Γ G ε Α ins τ₀ v₁ := by
  rcases h with hf | ⟨_, hs, b, hb, hf⟩
  · exact Or.inr ⟨hε, h₀.transRule hsound, τ, h₀, hf⟩
  · exact Or.inr ⟨hε, h₀.transRule hs, b, h₀.transRule hb, hf⟩

/-- The evidence along a step on the left: at `∘` by the backward transport of the mixed
    forgettability (`ForgettableMixed.of_subtype`), at `ε ≠ ∘` by `ForgetEvidence.of_left`. -/
theorem ForgetEvidence.backward {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {ins : Bool}
    {τ₀ τ v₁ : Value} (hw : τ₀.WellFormedL D Δ.toBC) (hl : τ₀.Closed)
    (h₀ : SubtypeMixed D Δ Γ G ε Α τ₀ τ) (hsound : SubtypeMixed D Δ Γ G ε Α τ v₁)
    (h : ForgetEvidence D Δ Γ G ε Α ins τ v₁) :
    ForgetEvidence D Δ Γ G ε Α ins τ₀ v₁ := by
  by_cases hε : ε = .circ
  · subst hε
    exact Or.inl (LLBCA.ForgettableMixed.of_subtype hD hw hl h₀ h.circ)
  · exact ForgetEvidence.of_left hε h₀ hsound h

/-- The evidence read at `∘` (PMTF-5): the forgettability itself, read by P-kill, or the
    backward transport at `∘` (`ForgettableMixed.of_subtype`) of the forgettability of the
    type above. -/
theorem ForgetEvidence.pkill {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {ins : Bool}
    {τ v₁ : Value} (hw : τ.WellFormedL D Δ.toBC) (hl : τ.Closed)
    (h : ForgetEvidence D Δ Γ G ε Α ins τ v₁) : ForgettableMixed D Δ Γ G .circ Α ins τ := by
  rcases h with hf | ⟨_, _, b, hb, hf⟩
  · exact hf.pkill
  · exact LLBCA.ForgettableMixed.of_subtype hD hw hl hb.pkill hf.pkill

/-- A reservation guard at a dead lifetime `α` is a guard at `none`: `kill(Γ, α) ≡ Γ`. -/
theorem ForgettableMixed.guard_none_of_dead {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {α : Option Lifetime}
    {τ_p τ_c : Value} (hd : LftDead Γ.toLftCtx α)
    (hf : ForgettableMixed D Δ Γ G ε ∅ false (.mutBorrow α τ_p τ_c)) :
    ForgettableMixed D Δ Γ G ε ∅ false (.mutBorrow none τ_p τ_c) := by
  cases hf with
  | mutBorrow he hgb hfc =>
      injection he
      subst_free
      exact .mutBorrow (β := none) rfl
        (by rw [LLBCA.LftCtx.kill_none]; exact hgb.monoM (MLe.kill_dead hd)) hfc
  | _ => simp only [reduceCtorEq] at *

mutual

/-- Subtyping without an unrestricted `Subtype-Trans` constructor, enriched
    with a folded structure comparison and focused reserved conversions.
    Recursive continuations retain their explicit height certificates. -/
inductive _root_.BorrowCheck.LLBCA.SubtypeMixedTFP (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime)
    (ε : LLBCA.Polarity) :
    LLBCA.LftCtx → LftSet → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ τ : Value},
      v₀ = τ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ τ
  | literalValue : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  | symbolicElim : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  | symbolicSubtype : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.lit τ_lit) (.lit τ'_lit) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  | ifThenElse : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value}
      {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ₀ τ'₀ → LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ₁ τ'₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Focus symbolic elimination at the literal annotation of the source. -/
  | symbolicLeft : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v w : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.lit τ_lit) w →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v w
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ'_p τ_p →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (insert β Α) τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  | resLoan : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ'_p τ_p →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ_f τ'_f →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  | resBorrow : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ'_f τ_f →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Focused activation after shortening the reservation to none. The current
      is first relaxed (core `Subtype`, at the reservation's filter) to an
      intermediate `e`, which carries the activation guard. -/
  | resLoanLeft : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f e : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeMixed D Δ Γ G ε (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      ForgettableMixed D Δ Γ G ε ∅ false (.mutBorrow none τ_p e) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.mutLoan β τ_f) v₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  | resBorrowLeft : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  | resLoanRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ (.mutLoan β τ_f) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Reverse at none, followed by the permitted increase of reservation α. -/
  | resBorrowRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τs[i] τs'[i]) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      ForgetEvidence D Δ Γ G ε Α false τ v₁ →
      Compat D τ_b τ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε (Γ.kill α) Α τ τ' →
      ForgetEvidence D Δ Γ G ε Α true τ v₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (insert α Α) τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        LLBCA.SubtypeMixedVTFP D Δ G ε Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), ε ≠ .circ → LLBCA.TyParamGuarded D T_d j →
        SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), LLBCA.SubtypeMixedTFP D Δ G ε Γ Α υs[k] υs'[k]) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), LLBCA.SubtypeMixedTFP D Δ G ε Γ Α υs[k] τf[k]) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τf[k] υs[k]) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Proof-only folded comparison via a structure's unfold/refold round trip.
      Metadata is compatible; instantiated fields carry the recursive comparison. -/
  | adtStructAdt : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- SubtypeMixed-FnPtr (and `-FnPtr-Pos`, `-FnPtr-Link`, `-FnPtr-Neg-*`). Function pointer
      types are opaque to the trans-free normal form: the whole comparison is a leaf of
      `⊢_G^ε ≤` at `∅` (the function-pointer rules ignore the index); at `∘` it is BC's
      subtyping in `kill(Γ, G)` (`SubtypeMixed.toKill`, `SubtypeMixed.of_kill_fnPtr`). -/
  | fnPtr : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n' C' τs' τ' →
      SubtypeMixed D Δ Γ G ε ∅ v₀ v₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁
  /-- Proof-only (not a rule), available at `ε ≠ ∘` only: transitivity restricted to a
      middle `Subtype-Adt` step. The cut at `ε ≠ ∘` emits it where the `∘` cut pushes the
      argument comparisons into instantiated field types (the substitution lemmas are
      `∘`-only: a contravariant `fn(T)` field needs `B ≤^{−Γ_b} A` from `B ≤^{±Γ_b} A`).
      Sound by two `transRule`s around `Subtype-Adt`. -/
  | adtVia : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      ε ≠ .circ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ (.adt T (αs.map LftVar.ofOpt) τs) →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        LLBCA.SubtypeMixedVTFP D Δ G ε Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), LLBCA.TyParamGuarded D T_d j →
        SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.adt T (αs'.map LftVar.ofOpt) τs') v₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁

/-- Trans-free mirror of `SubtypeV`. Like `SubtypeV` it carries no index; its
    three constructors call `SubtypeMixedTF` at `∅`. -/
inductive _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime)
    (ε : LLBCA.Polarity) :
    LLBCA.LftCtx → Variance → Value → Value → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LLBCA.LftCtx} {τ τ' : Value},
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ τ' →
      LLBCA.SubtypeMixedVTFP D Δ G ε Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LLBCA.LftCtx} {τ τ' : Value},
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ' τ →
      LLBCA.SubtypeMixedVTFP D Δ G ε Γ .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {Γ : LLBCA.LftCtx} {τ τ' : Value},
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ' τ →
      LLBCA.SubtypeMixedVTFP D Δ G ε Γ .invariant τ τ'

end

/-- The trans-free judgement at `∘` (the form used by the cut elimination below). -/
abbrev _root_.BorrowCheck.LLBCA.SubtypeMixedTF (D : DeclCtx) (Δ : LLBCA.TyVarCtx)
    (G : Finset Lifetime) : LLBCA.LftCtx → LftSet → Value → Value → Prop :=
  LLBCA.SubtypeMixedTFP D Δ G .circ

/-- `SubtypeMixedVTFP` at `∘`. -/
abbrev _root_.BorrowCheck.LLBCA.SubtypeMixedVTF (D : DeclCtx) (Δ : LLBCA.TyVarCtx)
    (G : Finset Lifetime) : LLBCA.LftCtx → Variance → Value → Value → Prop :=
  LLBCA.SubtypeMixedVTFP D Δ G .circ

open LLBCA (SubtypeMixedTF SubtypeMixedVTF SubtypeMixedTFP SubtypeMixedVTFP)

/- Finite certificates count only auxiliary rule nodes. Core shared-subtyping
   and forgettability premises remain opaque leaves. Every recursive premise
   has the predecessor budget, including variance-companion premises. -/
mutual

inductive SubtypeMTFHeight (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime)
    (ε : LLBCA.Polarity) :
    Nat → LLBCA.LftCtx → LftSet → Value → Value → Prop where
  | refl {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ τ} :
      v₀ = τ → SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ τ
  | literalValue {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ lit} :
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | symbolicElim {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ s τ_lit} :
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | symbolicSubtype {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ s τ_lit τ'_lit} :
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SubtypeMTFHeight D Δ G ε n Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | ifThenElse {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s} :
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeMTFHeight D Δ G ε n Γ Α τ₀ τ'₀ → SubtypeMTFHeight D Δ G ε n Γ Α τ₁ τ'₁ →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | symbolicLeft {n : Nat} {Γ : LLBCA.LftCtx} {Α v w s τ_lit} :
      v = .symbolic s τ_lit →
      SubtypeMTFHeight D Δ G ε n Γ Α (.lit τ_lit) w →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v w
  | mutBorrow {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ_p τ'_p τ_c τ'_c} {α β : Option Lifetime} :
      v₀ = .mutBorrow α τ_p τ_c → v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeMTFHeight D Δ G ε n Γ ∅ τ'_p τ_p →
      SubtypeMTFHeight D Δ G ε n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | shrBorrow {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrBorrow α τ → v₁ = .shrBorrow β τ' →
      LftGe Γ α β → SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | mutLoan {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' →
      LftLe Γ α β → SubtypeMTFHeight D Δ G ε n Γ Α τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | shrLoan {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = .shrLoan β τ' →
      LftLe Γ α β → SubtypeMTFHeight D Δ G ε n Γ (insert β Α) τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | resLoan {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ_p τ'_p τ_c τ'_c τ_f τ'_f} {α α' β β' : Option Lifetime} :
      v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeMTFHeight D Δ G ε n Γ ∅ τ'_p τ_p →
      SubtypeMTFHeight D Δ G ε n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeMTFHeight D Δ G ε n Γ Α τ_f τ'_f →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | resBorrow {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ_p τ'_p τ_f τ'_f} {α α' β β' : Option Lifetime} :
      v₀ = .resBorrow α τ_p β τ_f → v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeMTFHeight D Δ G ε n Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeMTFHeight D Δ G ε n Γ ∅ τ'_f τ_f →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | resLoanLeft {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ_p τ_c τ_f e} {α β : Option Lifetime} :
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeMixed D Δ Γ G ε (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      ForgettableMixed D Δ Γ G ε ∅ false (.mutBorrow none τ_p e) →
      SubtypeMTFHeight D Δ G ε n Γ Α (.mutLoan β τ_f) v₁ →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | resBorrowLeft {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ_p τ_f} {α β : Option Lifetime} :
      v₀ = .resBorrow α τ_p β τ_f → LftDead Γ α →
      SubtypeMTFHeight D Δ G ε n Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | resLoanRight {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ_p τ_c τ_f} {α β : Option Lifetime} :
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeMTFHeight D Δ G ε n Γ Α v₀ (.mutLoan β τ_f) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | resBorrowRight {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ_p τ_f} {α β : Option Lifetime} :
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeMTFHeight D Δ G ε n Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | shrLoanSubsumed {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = τ' → β ∈ Α → LftLe Γ α β →
      SubtypeMTFHeight D Δ G ε n Γ Α τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | box {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} :
      v₀ = .box τ → v₁ = .box τ' → SubtypeMTFHeight D Δ G ε n Γ Α τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | tuple {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τs τs'} :
      v₀ = .tuple τs → v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), SubtypeMTFHeight D Δ G ε n Γ Α τs[i] τs'[i]) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | bot {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ_b} :
      v₀ = τ → v₁ = .bot τ_b → ForgetEvidence D Δ Γ G ε Α false τ v₁ → Compat D τ_b τ →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | mutLoanDeadLeft {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = .mutLoan α τ → v₁ = τ' → LftDead Γ α →
      SubtypeMTFHeight D Δ G ε n Γ Α τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | shrLoanDeadLeft {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = τ' → LftDead Γ α →
      SubtypeMTFHeight D Δ G ε n Γ Α τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | mutLoanRight {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .mutLoan α τ' →
      SubtypeMTFHeight D Δ G ε n (Γ.kill α) Α τ τ' → ForgetEvidence D Δ Γ G ε Α true τ v₁ →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | mutLoanSame {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .mutLoan α τ' → SubtypeMTFHeight D Δ G ε n Γ Α τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | shrLoanRight {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .shrLoan α τ' →
      SubtypeMTFHeight D Δ G ε n Γ (insert α Α) τ τ' →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | adt {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ T T_d τs τs'} {αs αs' : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVMTFHeight D Δ G ε n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), ε ≠ .circ → LLBCA.TyParamGuarded D T_d j →
        SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | cons {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ T i τs τs' υs υs'} :
      v₀ = .cons T i τs υs → v₁ = .cons T i τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeMTFHeight D Δ G ε n Γ Α υs[k] υs'[k]) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | consAdt {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ T T_d i τs τs' υs τf} {αs' : List (Option Lifetime)} :
      v₀ = .cons T i τs υs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      i < T_d.constructors.length → T_d.fieldTypes i αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeMTFHeight D Δ G ε n Γ Α υs[k] τf[k]) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | adtStruct {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ T T_d τs τs' υs τf} {αs : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .cons T 0 τs' υs → D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length → T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf → (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeMTFHeight D Δ G ε n Γ Α τf[k] υs[k]) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | adtStructAdt {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ T T_d τs τs'} {αs αs' : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length → αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeMTFHeight D Δ G ε n Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | fnPtr {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ m m' C C' τs τs' τ τ'} :
      v₀ = .fnPtr m C τs τ → v₁ = .fnPtr m' C' τs' τ' →
      LLBCA.SubtypeMixed D Δ Γ G ε ∅ v₀ v₁ →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁
  | adtVia {n : Nat} {Γ : LLBCA.LftCtx} {Α v₀ v₁ T T_d τs τs'} {αs αs' : List (Option Lifetime)} :
      ε ≠ .circ →
      SubtypeMTFHeight D Δ G ε n Γ Α v₀ (.adt T (αs.map LftVar.ofOpt) τs) →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVMTFHeight D Δ G ε n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), LLBCA.TyParamGuarded D T_d j →
        SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeMTFHeight D Δ G ε n Γ Α (.adt T (αs'.map LftVar.ofOpt) τs') v₁ →
      SubtypeMTFHeight D Δ G ε (n + 1) Γ Α v₀ v₁

inductive SubtypeVMTFHeight (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime)
    (ε : LLBCA.Polarity) :
    Nat → LLBCA.LftCtx → Variance → Value → Value → Prop where
  | covariant {n : Nat} {Γ : LLBCA.LftCtx} {τ τ'} :
      SubtypeMTFHeight D Δ G ε n Γ ∅ τ τ' →
      SubtypeVMTFHeight D Δ G ε (n + 1) Γ .covariant τ τ'
  | contravariant {n : Nat} {Γ : LLBCA.LftCtx} {τ τ'} :
      SubtypeMTFHeight D Δ G ε n Γ ∅ τ' τ →
      SubtypeVMTFHeight D Δ G ε (n + 1) Γ .contravariant τ τ'
  | invariant {n : Nat} {Γ : LLBCA.LftCtx} {τ τ'} :
      SubtypeMTFHeight D Δ G ε n Γ ∅ τ τ' → SubtypeMTFHeight D Δ G ε n Γ ∅ τ' τ →
      SubtypeVMTFHeight D Δ G ε (n + 1) Γ .invariant τ τ'

end

/-- **Soundness of the trans-free judgement at every polarity**: `⊢_TF^ε ≤ ⇒ ⊢_G^ε ≤`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.toSubtype {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) : SubtypeMixed D Δ Γ G ε Α v₀ v₁ := by
  refine SubtypeMixedTFP.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => SubtypeMixed D Δ Γ G ε Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => SubtypeMixedV D Δ Γ G ε q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant h
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
      exact .resLoan he₀ he₁ hα hβ ihp ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
      exact .resBorrow he₀ he₁ hα hβ ihp ihf
  case resLoanLeft =>
      intros; rename_i he _ hcf hs hce hguard _ ih
      subst he
      exact .transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) hs (.refl rfl))
        (.transRule (.resLoanActivate rfl rfl .empty (hce.symm.trans hcf) hguard) ih)
  case resBorrowLeft =>
      intros; rename_i he hd _ ih
      exact .transRule (.resBorrowActivate he rfl hd) ih
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ ih
      exact .transRule ih (.resLoanDeadRight rfl he hd hpc hcf)
  case resBorrowRight =>
      intros; rename_i he _ ih
      exact .transRule ih
        (.transRule (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl he (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  case refl => intro _ _ _ _ he; exact .refl he
  case fnPtr =>
      intros; rename_i he₀ he₁ h
      exact h.retarget_alpha_pol (LLBCA.AlphaRetargetIn.empty _ _)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih
      exact .symbolicSubtype he₀ he₁ ih
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case symbolicLeft =>
      intros; rename_i he hs ih
      exact .transRule (.symbolicElim he rfl) ih
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc
      exact .mutBorrow he₀ he₁ hlft ihp ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss
      exact .shrBorrow he₀ he₁ hlft hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .mutLoan he₀ he₁ hlft ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .shrLoan he₀ he₁ hlft ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih
      exact .shrLoanSubsumed he₀ he₁ hmem hlft ih
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih
      exact .box he₀ he₁ ih
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih
      exact .tuple he₀ he₁ hlen ih
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc
      rcases hf with hf | ⟨_, hs, _⟩
      · exact .bot he₀ he₁ hf hc
      · subst he₀ he₁
        exact hs
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .mutLoanDeadLeft he₀ he₁ hdead ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .shrLoanDeadLeft he₀ he₁ hdead ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih
      rcases hf with hf | ⟨_, hs, _⟩
      · exact .mutLoanRight he₀ he₁ ih hf
      · subst he₀ he₁
        exact hs
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .mutLoanSame he₀ he₁ ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .shrLoanRight he₀ he₁ ih
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hbc ihτ
      exact .adt he₀ he₁ hd hlenα hlenτ hα ihτ hbc
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ ihυ
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ ihυ
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ ihυ
  case adtStructAdt =>
      intro Γ Α v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat _ ih
      have hu : SubtypeMixed D Δ Γ G ε Α v₀ (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
        .adtStruct he₀ rfl hd hlenα hone rfl (fun _ _ => .refl rfl)
          rfl rfl (fun _ _ => .refl rfl)
      have hn : 0 < T_d.constructors.length := by omega
      have hlenf : (T_d.fieldTypes 0 αs τs).length =
          (T_d.fieldTypes 0 αs' τs').length := by
        simp only [TypeDecl.fieldTypes, List.length_map]
      exact .transRule hu (.consAdt rfl he₁ hd hlenα' hlenτ hcompat hn rfl hlenf ih)
  case adtVia =>
      intro _ _ _ _ _ _ _ _ _ _ hne _ hd hlenα hα hlenτ _ hbc _ ihl ihτ ihr
      exact .transRule (.transRule ihl (.adt rfl rfl hd hlenα hlenτ hα ihτ
        (fun j hj _ hg => hbc j hj hg))) ihr
  case covariant => intro _ _ _ _ ih; exact .covariant ih
  case contravariant => intro _ _ _ _ ih; exact .contravariant ih
  case invariant => intro _ _ _ _ _ ih ih'; exact .invariant ih ih'

/-- Trans-free subtyping relates closed values to closed values. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.toSubtype.pkill.closed_iff hD

/-- The `SubtypeMixedVTF` companion of `SubtypeMixedTFP.toSubtype`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.toSubtypeV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx}
    {q : Variance} {τ τ' : Value} (h : SubtypeMixedVTFP D Δ G ε Γ q τ τ') :
    SubtypeMixedV D Δ Γ G ε q τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toSubtype
  | contravariant h => exact .contravariant h.toSubtype
  | invariant h h' => exact .invariant h.toSubtype h'.toSubtype

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.retarget_alpha {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeMixedTFP D Δ G ε Γ Α' v₀ v₁ := by
  refine SubtypeMixedTFP.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, AlphaRetarget Γ Α Α' → SubtypeMixedTFP D Δ G ε Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant h Α' hΑ
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ hΑ''.filterLe) (ihf Α'' hΑ'')
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf ihp _ Α'' hΑ''
      exact .resBorrow he₀ he₁ hα hβ (ihp _ hΑ''.filterLe) hf
  case resLoanLeft =>
      intros; rename_i he hpc hcf hs hce hf _ ih Α'' hΑ''
      exact .resLoanLeft he hpc hcf (hs.retarget_alpha_pol hΑ''.filterLe) hce hf (ih Α'' hΑ'')
  case resBorrowLeft =>
      intros; rename_i he hd _ ih Α'' hΑ''
      exact .resBorrowLeft he hd (ih Α'' hΑ'')
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ ih Α'' hΑ''
      exact .resLoanRight he hd hpc hcf (ih Α'' hΑ'')
  case resBorrowRight =>
      intros; rename_i he _ ih Α'' hΑ''
      exact .resBorrowRight he (ih Α'' hΑ'')
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case fnPtr =>
      intros; rename_i he₀ he₁ h _ _
      exact .fnPtr he₀ he₁ h
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Α' hΑ
      exact .symbolicSubtype he₀ he₁ (ih Α' hΑ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Α' hΑ
      exact .ifThenElse he₀ he₁ (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case symbolicLeft =>
      intros; rename_i he hs ih Α' hΑ
      exact .symbolicLeft he (ih Α' hΑ)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hp _ _ ihc _ hΑ''
      exact .mutBorrow he₀ he₁ hle hp (ihc _ hΑ''.filterLe)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ _
      exact .shrBorrow he₀ he₁ hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .shrLoan he₀ he₁ hle (ih (insert β Α'') (hΑ''.insert_le (LftLe.refl rfl)))
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih Α'' hΑ''
      rcases hΑ'' _ hmem with hdead | ⟨β', hmem', hle'⟩
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hdead hle) (ih Α'' hΑ'')
      · exact .shrLoanSubsumed he₀ he₁ hmem' (LftLe.trans hle hle') (ih Α'' hΑ'')
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .box he₀ he₁ (ih Α'' hΑ'')
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih Α'' hΑ''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi Α'' hΑ'')
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _ hΑ''
      exact .bot he₀ he₁ (hf.change_alpha hΑ'') hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Α'' hΑ''
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Α'' hΑ''
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case mutLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hf ih Α'' hΑ''
      exact .mutLoanRight he₀ he₁ (ih Α'' (hΑ''.kill α)) (hf.change_alpha hΑ'')
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanSame he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .shrLoanRight he₀ he₁ (ih (insert α Α'') (hΑ''.insert_le (LftLe.refl rfl)))
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ hτ hbc _ _ _
      exact .adt he₀ he₁ hd hlenα hα hlenτ hτ hbc
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => ihυ k hk Α'' hΑ'')
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ Α'' hΑ''
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ Α'' hΑ''
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStructAdt =>
      intros; rename_i he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat _ ih Α'' hΑ''
      exact .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat
        (fun k hk => ih k hk Α'' hΑ'')
  case adtVia =>
      intro _ _ _ _ _ _ _ _ _ _ hne _ hd hlenα hα hlenτ hτ hbc _ ihl _ ihr Α'' hΑ''
      exact .adtVia hne (ihl Α'' hΑ'') hd hlenα hα hlenτ hτ hbc (ihr Α'' hΑ'')
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- **Weakening in `Α`.** -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.mono_alpha {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    SubtypeMixedTFP D Δ G ε Γ Α' v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.of_subset hsub)

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.of_empty_alpha {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeMixedTFP D Δ G ε Γ ∅ v₀ v₁) :
    SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- Moving the innermost element of the index up the lifetime order. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.relax_insert {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Value}
    (h : SubtypeMixedTFP D Δ G ε Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    SubtypeMixedTFP D Δ G ε Γ (insert β' Α) v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.same.insert_le hle)

/-! ### Weakening — index-free mirror of `Subtype.mono` -/

/-- Trans-free subtyping is preserved by context weakening. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.mono {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ Γ' : LLBCA.LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hΓΓ' : MLe G Γ Γ') (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) :
    SubtypeMixedTFP D Δ G ε Γ' Α v₀ v₁ := by
  refine SubtypeMixedTFP.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ∀ Γ', MLe G Γ Γ' → SubtypeMixedTFP D Δ G ε Γ' Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ∀ Γ', MLe G Γ Γ' → SubtypeMixedVTFP D Δ G ε Γ' q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant h Γ' hΓΓ'
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf _ hΓ
      exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp _ hΓ)
        ((ihc _ hΓ).retarget_alpha (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ.1)))
        (ihf _ hΓ)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ hΓ
      exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        ((ihp _ hΓ).retarget_alpha (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ.1)))
        (ihf _ hΓ)
  case resLoanLeft =>
      intros; rename_i he hpc hcf hs hce hf _ ih _ hΓ
      exact .resLoanLeft he hpc hcf
        ((hs.monoM hΓ).retarget_alpha_pol (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ.1)))
        hce (hf.monoM hΓ) (ih _ hΓ)
  case resBorrowLeft =>
      intros; rename_i he hd _ ih _ hΓ
      exact .resBorrowLeft he (hΓ.lftDead hd) (ih _ hΓ)
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ ih _ hΓ
      exact .resLoanRight he (hΓ.lftDead hd) hpc hcf (ih _ hΓ)
  case resBorrowRight =>
      intros; rename_i he _ ih _ hΓ
      exact .resBorrowRight he (ih _ hΓ)
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case fnPtr =>
      intros; rename_i he₀ he₁ h Γ' hΓ
      exact .fnPtr he₀ he₁ (h.monoM hΓ)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case symbolicLeft =>
      intros; rename_i he hs ih Γ' hΓ
      exact .symbolicLeft he (ih Γ' hΓ)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ ihp ihc _ hΓ
      exact .mutBorrow he₀ he₁ (hΓ.lftLe hle) (ihp _ hΓ)
        ((ihc _ hΓ).retarget_alpha (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ.1)))
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ hΓ
      exact .shrBorrow he₀ he₁ (hΓ.lftLe hle) (hss.monoM hΓ)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ
      exact .mutLoan he₀ he₁ (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ
      exact .shrLoan he₀ he₁ (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ
      exact .shrLoanSubsumed he₀ he₁ hmem (hΓ.lftLe hle) (ih _ hΓ)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .box he₀ he₁ (ih _ hΓ)
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih _ hΓ
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi _ hΓ)
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _ hΓ
      exact .bot he₀ he₁ (hf.monoM hΓ) hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ
      exact .mutLoanDeadLeft he₀ he₁ (hΓ.lftDead hdead) (ih _ hΓ)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ
      exact .shrLoanDeadLeft he₀ he₁ (hΓ.lftDead hdead) (ih _ hΓ)
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih _ hΓ
      exact .mutLoanRight he₀ he₁ (ih _ (hΓ.kill _)) (hf.monoM hΓ)
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .mutLoanSame he₀ he₁ (ih _ hΓ)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .shrLoanRight he₀ he₁ (ih _ hΓ)
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hbc ih _ hΓ
      exact .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓ.1 (hα i hi))
        hlenτ (fun j hj => ih j hj _ hΓ) (fun j hj hne hg => (hbc j hj hne hg).mono hΓ.1)
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ _ hΓ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => ihυ k hk _ hΓ)
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ _ hΓ
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ _ hΓ
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStructAdt =>
      intros; rename_i he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat _ ih _ hΓ
      exact .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat
        (fun k hk => ih k hk _ hΓ)
  case adtVia =>
      intro _ _ _ _ _ _ _ _ _ _ hne _ hd hlenα hα hlenτ _ hbc _ ihl ih ihr _ hΓ
      exact .adtVia hne (ihl _ hΓ) hd hlenα (fun i hi => LftComp.mono hΓ.1 (hα i hi))
        hlenτ (fun j hj => ih j hj _ hΓ) (fun j hj hg => (hbc j hj hg).mono hΓ.1) (ihr _ hΓ)
  case covariant => intro _ _ _ _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intro _ _ _ _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intro _ _ _ _ _ ih ih' _ hΓ; exact .invariant (ih _ hΓ) (ih' _ hΓ)

/-- The `SubtypeMixedVTF` companion of `SubtypeMixedTFP.mono`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.mono {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ Γ' : LLBCA.LftCtx}
    {q : Variance} {τ τ' : Value} (hΓΓ' : MLe G Γ Γ')
    (h : SubtypeMixedVTFP D Δ G ε Γ q τ τ') : SubtypeMixedVTFP D Δ G ε Γ' q τ τ' := by
  cases h with
  | covariant h => exact .covariant (SubtypeMixedTFP.mono hΓΓ' h)
  | contravariant h => exact .contravariant (SubtypeMixedTFP.mono hΓΓ' h)
  | invariant h h' => exact .invariant (SubtypeMixedTFP.mono hΓΓ' h) (SubtypeMixedTFP.mono hΓΓ' h')

/-! ### Compatibility and well-formedness, routed through soundness -/

private theorem SubtypeMTFHeight.erase {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeMTFHeight D Δ G ε n Γ Α v w) : SubtypeMixedTFP D Δ G ε Γ Α v w := by
  refine SubtypeMTFHeight.rec
    (motive_1 := fun _ Γ Α v w _ => SubtypeMixedTFP D Δ G ε Γ Α v w)
    (motive_2 := fun _ Γ p v w _ => SubtypeMixedVTFP D Δ G ε Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
    exact .resLoan he₀ he₁ hα hβ ihp ihc ihf
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
    exact .resBorrow he₀ he₁ hα hβ ihp ihf
  case resLoanLeft =>
    intros; rename_i he hpc hcf hs hce hf _ ih
    exact .resLoanLeft he hpc hcf hs hce hf ih
  case resBorrowLeft =>
    intros; rename_i he hd _ ih
    exact .resBorrowLeft he hd ih
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih
    exact .resLoanRight he hd hpc hcf ih
  case resBorrowRight =>
    intros; rename_i he _ ih
    exact .resBorrowRight he ih
  case refl => intros; rename_i he; exact .refl he
  case fnPtr =>
      intros; rename_i he₀ he₁ h
      exact .fnPtr he₀ he₁ h
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih
      exact .symbolicSubtype he₀ he₁ ih
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case symbolicLeft =>
      intros; rename_i he hs ih
      exact .symbolicLeft he ih
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc
    exact .mutBorrow he₀ he₁ hle ihp ihc
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs
    exact .shrBorrow he₀ he₁ hle hs
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    exact .mutLoan he₀ he₁ hle ih
  case shrLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    exact .shrLoan he₀ he₁ hle ih
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ hm hle _ ih
    exact .shrLoanSubsumed he₀ he₁ hm hle ih
  case box => intros; rename_i he₀ he₁ _ ih; exact .box he₀ he₁ ih
  case tuple => intros; rename_i he₀ he₁ hn _ ih; exact .tuple he₀ he₁ hn ih
  case bot => intros; rename_i he₀ he₁ hf hc; exact .bot he₀ he₁ hf hc
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    exact .mutLoanDeadLeft he₀ he₁ hd ih
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    exact .shrLoanDeadLeft he₀ he₁ hd ih
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ hf ih
    exact .mutLoanRight he₀ he₁ ih hf
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih
    exact .mutLoanSame he₀ he₁ ih
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    exact .shrLoanRight he₀ he₁ ih
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hbc ih
    exact .adt he₀ he₁ hd hnα hl hnτ ih hbc
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ ih
    exact .cons he₀ he₁ hnτ hc hnυ ih
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hi hf hnυ _ ih
    exact .consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ ih
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hnτ hc hf hnυ _ ih
    exact .adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ ih
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hnα hnα' hnτ hc _ ih
    exact .adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc ih
  case adtVia =>
    intros; rename_i hne _ hd hnα hl hnτ _ hbc _ ihl ih ihr
    exact .adtVia hne ihl hd hnα hl hnτ ih hbc ihr
  case covariant => intros; rename_i _ ih; exact .covariant ih
  case contravariant => intros; rename_i _ ih; exact .contravariant ih
  case invariant => intros; rename_i _ _ ih ih'; exact .invariant ih ih'

private theorem SubtypeMTFHeight.pos {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeMTFHeight D Δ G ε n Γ Α v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SubtypeVMTFHeight.pos {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n : Nat} {Γ : LLBCA.LftCtx} {p : Variance} {v w : Value}
    (h : SubtypeVMTFHeight D Δ G ε n Γ p v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SubtypeMTFHeight.transport {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeMTFHeight D Δ G ε n Γ Α v w) :
    ∀ {m Γ' Α'}, n ≤ m → MLe G Γ Γ' → AlphaRetarget Γ' Α Α' →
      SubtypeMTFHeight D Δ G ε m Γ' Α' v w := by
  refine SubtypeMTFHeight.rec
    (motive_1 := fun n Γ Α v w _ =>
      ∀ {m Γ' Α'}, n ≤ m → MLe G Γ Γ' → AlphaRetarget Γ' Α Α' →
        SubtypeMTFHeight D Δ G ε m Γ' Α' v w)
    (motive_2 := fun n Γ p v w _ =>
      ∀ {m Γ'}, n ≤ m → MLe G Γ Γ' → SubtypeVMTFHeight D Δ G ε m Γ' p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp (by omega) hΓ AlphaRetarget.empty)
      (ihc (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ.1 hΑ)) (ihf (by omega) hΓ hΑ)
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ.1 hΑ))
      (ihf (by omega) hΓ AlphaRetarget.empty)
  case resLoanLeft =>
    intros; rename_i he hpc hcf hs hce hf _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanLeft he hpc hcf
      ((hs.monoM hΓ).retarget_alpha_pol (AlphaRetarget.filterLe_ctxLe hΓ.1 hΑ)) hce
      (hf.monoM hΓ) (ih (by omega) hΓ hΑ)
  case resBorrowLeft =>
    intros; rename_i he hd _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowLeft he (hΓ.lftDead hd) (ih (by omega) hΓ hΑ)
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanRight he (hΓ.lftDead hd) hpc hcf (ih (by omega) hΓ hΑ)
  case resBorrowRight =>
    intros; rename_i he _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowRight he (ih (by omega) hΓ hΑ)
  case refl =>
    intro n Γ Α v τ he m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .refl he
  case literalValue =>
    intros; rename_i he₀ he₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .literalValue he₀ he₁
  case fnPtr =>
    intros; rename_i he₀ he₁ h m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .fnPtr he₀ he₁ (h.monoM hΓ)
  case symbolicElim =>
    intros; rename_i he₀ he₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicElim he₀ he₁
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ hs ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicSubtype he₀ he₁ (ih (by omega) hΓ hΑ)
  case ifThenElse =>
    intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .ifThenElse he₀ he₁ (ih₀ (by omega) hΓ hΑ) (ih₁ (by omega) hΓ hΑ)
  case symbolicLeft =>
    intros; rename_i he hs ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicLeft he (ih (by omega) hΓ hΑ)
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutBorrow he₀ he₁ (hΓ.lftLe hle)
      (ihp (by omega) hΓ AlphaRetarget.empty)
      (ihc (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ.1 hΑ))
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrBorrow he₀ he₁ (hΓ.lftLe hle) (hs.monoM hΓ)
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoan he₀ he₁ (hΓ.lftLe hle) (ih (by omega) hΓ hΑ)
  case shrLoan =>
    intros; rename_i he₀ he₁ hle _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoan he₀ he₁ (hΓ.lftLe hle)
      (ih (by omega) hΓ (hΑ.insert_le (.refl rfl)))
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ hm hle _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rcases hΑ _ hm with hd | ⟨β', hm', hle'⟩
    · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hd (hΓ.lftLe hle))
        (ih (by omega) hΓ hΑ)
    · exact .shrLoanSubsumed he₀ he₁ hm' (LftLe.trans (hΓ.lftLe hle) hle')
        (ih (by omega) hΓ hΑ)
  case box =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .box he₀ he₁ (ih (by omega) hΓ hΑ)
  case tuple =>
    intros; rename_i he₀ he₁ hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .tuple he₀ he₁ hlen (fun i hi => ih i hi (by omega) hΓ hΑ)
  case bot =>
    intros; rename_i he₀ he₁ hf hc m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .bot he₀ he₁ ((hf.monoM hΓ).change_alpha hΑ) hc
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanDeadLeft he₀ he₁ (hΓ.lftDead hd) (ih (by omega) hΓ hΑ)
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoanDeadLeft he₀ he₁ (hΓ.lftDead hd) (ih (by omega) hΓ hΑ)
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ hf ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanRight he₀ he₁ (ih (by omega) (hΓ.kill _) (hΑ.kill _))
      ((hf.monoM hΓ).change_alpha hΑ)
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanSame he₀ he₁ (ih (by omega) hΓ hΑ)
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoanRight he₀ he₁ (ih (by omega) hΓ (hΑ.insert_le (.refl rfl)))
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hbc ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adt he₀ he₁ hd hnα (fun i hi => LftComp.mono hΓ.1 (hl i hi)) hnτ
      (fun j hj => ih j hj (by omega) hΓ) (fun j hj hne hg => (hbc j hj hne hg).mono hΓ.1)
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .cons he₀ he₁ hnτ hc hnυ (fun k hk => ih k hk (by omega) hΓ hΑ)
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hi hf hnυ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ (fun k hk => ih k hk (by omega) hΓ hΑ)
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hnτ hc hf hnυ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ
      (fun k hk => ih k hk (by omega) hΓ hΑ)
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hnα hnα' hnτ hc _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc
      (fun k hk => ih k hk (by omega) hΓ hΑ)
  case adtVia =>
    intros; rename_i hne _ hd hnα hl hnτ _ hbc _ ihl ih ihr m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtVia hne (ihl (by omega) hΓ hΑ) hd hnα (fun i hi => LftComp.mono hΓ.1 (hl i hi))
      hnτ (fun j hj => ih j hj (by omega) hΓ) (fun j hj hg => (hbc j hj hg).mono hΓ.1)
      (ihr (by omega) hΓ hΑ)
  case covariant =>
    intros; rename_i _ ih m Γ' hn hΓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .covariant (ih (by omega) hΓ AlphaRetarget.empty)
  case contravariant =>
    intros; rename_i _ ih m Γ' hn hΓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .contravariant (ih (by omega) hΓ AlphaRetarget.empty)
  case invariant =>
    intros; rename_i _ _ ih ih' m Γ' hn hΓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .invariant (ih (by omega) hΓ AlphaRetarget.empty)
      (ih' (by omega) hΓ AlphaRetarget.empty)

private theorem SubtypeMTFHeight.retarget {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n : Nat} {Γ : LLBCA.LftCtx} {Α Α' : LftSet} {v w : Value}
    (h : SubtypeMTFHeight D Δ G ε n Γ Α v w) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeMTFHeight D Δ G ε n Γ Α' v w :=
  h.transport (Nat.le_refl n) (MLe.refl Γ) hΑ

private theorem SubtypeMTFHeight.widen {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n m : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeMTFHeight D Δ G ε n Γ Α v w) (hn : n ≤ m) :
    SubtypeMTFHeight D Δ G ε m Γ Α v w :=
  h.transport hn (MLe.refl Γ) AlphaRetarget.same

private theorem SubtypeVMTFHeight.widen {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n m : Nat} {Γ : LLBCA.LftCtx} {p : Variance} {v w : Value}
    (h : SubtypeVMTFHeight D Δ G ε n Γ p v w) (hn : n ≤ m) :
    SubtypeVMTFHeight D Δ G ε m Γ p v w := by
  have hm : m ≠ 0 := by have := h.pos; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  cases h with
  | covariant h => exact .covariant (h.widen (by omega))
  | contravariant h => exact .contravariant (h.widen (by omega))
  | invariant h h' => exact .invariant (h.widen (by omega)) (h'.widen (by omega))


theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.hasHeight {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {Γ : LLBCA.LftCtx} {Α : LftSet} {v w : Value} (h : SubtypeMixedTFP D Δ G ε Γ Α v w) :
    ∃ n, SubtypeMTFHeight D Δ G ε n Γ Α v w := by
  refine SubtypeMixedTFP.rec
    (motive_1 := fun Γ Α v w _ => ∃ n, SubtypeMTFHeight D Δ G ε n Γ Α v w)
    (motive_2 := fun Γ p v w _ => ∃ n, SubtypeVMTFHeight D Δ G ε n Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nc, hc⟩ := ihc
    obtain ⟨nf, hf⟩ := ihf
    exact ⟨np + nc + nf + 1, .resLoan he₀ he₁ hα hβ
      (hp.widen (by omega)) (hc.widen (by omega)) (hf.widen (by omega))⟩
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nf, hf⟩ := ihf
    exact ⟨np + nf + 1, .resBorrow he₀ he₁ hα hβ
      (hp.widen (by omega)) (hf.widen (by omega))⟩
  case resLoanLeft =>
    intros; rename_i he hpc hcf hs hce hf _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resLoanLeft he hpc hcf hs hce hf hn⟩
  case resBorrowLeft =>
    intros; rename_i he hd _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resBorrowLeft he hd hn⟩
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resLoanRight he hd hpc hcf hn⟩
  case resBorrowRight =>
    intros; rename_i he _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resBorrowRight he hn⟩
  case refl => intros; rename_i he; exact ⟨1, .refl he⟩
  case fnPtr =>
      intros; rename_i he₀ he₁ h
      exact ⟨1, .fnPtr he₀ he₁ h⟩
  case symbolicLeft =>
    intros; rename_i he hs ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .symbolicLeft he hn⟩
  case literalValue => intros; exact ⟨1, .literalValue (by assumption) (by assumption)⟩
  case symbolicElim => intros; exact ⟨1, .symbolicElim (by assumption) (by assumption)⟩
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ hs ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .symbolicSubtype he₀ he₁ hn⟩
  case ifThenElse =>
    intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
    obtain ⟨n₀, hn₀⟩ := ih₀
    obtain ⟨n₁, hn₁⟩ := ih₁
    exact ⟨max n₀ n₁ + 1, .ifThenElse he₀ he₁
      (hn₀.widen (Nat.le_max_left ..)) (hn₁.widen (Nat.le_max_right ..))⟩
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nc, hc⟩ := ihc
    exact ⟨max np nc + 1, .mutBorrow he₀ he₁ hle
      (hp.widen (Nat.le_max_left _ _)) (hc.widen (Nat.le_max_right _ _))⟩
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs
    exact ⟨1, .shrBorrow he₀ he₁ hle hs⟩
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoan he₀ he₁ hle h⟩
  case shrLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoan he₀ he₁ hle h⟩
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ hm hle _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoanSubsumed he₀ he₁ hm hle h⟩
  case box =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .box he₀ he₁ h⟩
  case tuple =>
    intros; rename_i he₀ he₁ hlen _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .tuple he₀ he₁ hlen (fun i hi => hs ⟨i, hi⟩)⟩
  case bot => intros; rename_i he₀ he₁ hf hc; exact ⟨1, .bot he₀ he₁ hf hc⟩
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanDeadLeft he₀ he₁ hd h⟩
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoanDeadLeft he₀ he₁ hd h⟩
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ hf ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanRight he₀ he₁ h hf⟩
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanSame he₀ he₁ h⟩
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoanRight he₀ he₁ h⟩
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hbc ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adt he₀ he₁ hd hnα hl hnτ (fun j hj => hs ⟨j, hj⟩) hbc⟩
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .cons he₀ he₁ hnτ hc hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hi hf hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hnτ hc hf hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hnα hnα' hnτ hc _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc (fun k hk => hs ⟨k, hk⟩)⟩
  case adtVia =>
    intros; rename_i hne _ hd hnα hl hnτ _ hbc _ ihl ih ihr
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    obtain ⟨nl, hl'⟩ := ihl
    obtain ⟨nr, hr'⟩ := ihr
    exact ⟨max n (max nl nr) + 1, .adtVia hne (hl'.widen (by omega)) hd hnα hl hnτ
      (fun j hj => (hs ⟨j, hj⟩).widen (by omega)) hbc (hr'.widen (by omega))⟩
  case covariant =>
    intros; rename_i _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .covariant h⟩
  case contravariant =>
    intros; rename_i _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .contravariant h⟩
  case invariant =>
    intros; rename_i _ _ ih ih'
    obtain ⟨n, h⟩ := ih
    obtain ⟨n', h'⟩ := ih'
    exact ⟨max n n' + 1, .invariant
      (h.widen (Nat.le_max_left _ _)) (h'.widen (Nat.le_max_right _ _))⟩

/-- Trans-free subtyping implies compatibility (source well formed). -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.toCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ.toBC) (hc : v₀.Closed := by lcv_close) : Compat D v₀ v₁ :=
  h.toSubtype.pkill.toCompatRec hD h₀ hc

/-- `SubtypeMixedTFP.toCompat` read from the target. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.toCompat_target {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ.toBC) (hc : v₁.Closed := by lcv_close) : Compat D v₀ v₁ :=
  h.toSubtype.pkill.toCompatRec_target hD h₁ hc

/-- Trans-free subtyping preserves recursive well-formedness. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁)
    (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ.toBC ↔ v₁.WellFormedL D Δ.toBC :=
  h.toSubtype.pkill.wellFormedL_iff hD hc

/-! ### The composition package carried at variance-indexed premises

Mirror of `SharedSubtypeV.Comp`: at a variance-indexed premise `a ≤_q b` the
four one-sided compositions are recorded separately, each guarded by the
polarity that makes it available. This is the shape the `Subtype-Adt` case
composes. -/

/-- The composition package for a variance-indexed trans-free premise. The
    premise itself sits at the empty index — that is where `SubtypeV`'s three
    constructors put theirs — but the *partner* is arbitrary: composing against
    a derivation at `∅` imposes no constraint on the ambient index, since
    `AlphaRetarget Γ ∅ Α` holds for every `Α`. `SubstHdrTF` needs that
    generality. -/
def _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.Comp (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime) (Γ : LLBCA.LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {z : Value}, MLe G Γ Γ' →
      a.Closed → z.Closed → SubtypeMixedTFP D Δ G .circ Γ' Α b z → SubtypeMixedTFP D Δ G .circ Γ' Α a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
      w.Closed → b.Closed → SubtypeMixedTFP D Δ G .circ Γ' Α w a → SubtypeMixedTFP D Δ G .circ Γ' Α w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {z : Value}, MLe G Γ Γ' →
      b.Closed → z.Closed → SubtypeMixedTFP D Δ G .circ Γ' Α a z → SubtypeMixedTFP D Δ G .circ Γ' Α b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
      w.Closed → a.Closed → SubtypeMixedTFP D Δ G .circ Γ' Α w b → SubtypeMixedTFP D Δ G .circ Γ' Α w a)

/-- Compose the package on the left of a variance-indexed partner. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.Comp.compL {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeMixedVTFP.Comp D Δ G Γ q a b) (hΓ : MLe G Γ Γ') (ha : a.Closed) (hc : c.Closed)
    (g : SubtypeMixedVTFP D Δ G .circ Γ' q b c) : SubtypeMixedVTFP D Δ G .circ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ ha hc g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ hc ha g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ ha hc g)
        (h.2.2.2 Variance.le_invariant hΓ hc ha g')

/-- Compose the package on the right of a variance-indexed partner. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.Comp.compR {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeMixedVTFP.Comp D Δ G Γ q a b) (hΓ : MLe G Γ Γ') (hb : b.Closed) (hc : c.Closed)
    (g : SubtypeMixedVTFP D Δ G .circ Γ' q c a) : SubtypeMixedVTFP D Δ G .circ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ hc hb g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ hb hc g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ hc hb g)
        (h.2.2.1 Variance.le_invariant hΓ hb hc g')

/-! ### Variance-indexed smart constructors for `SubtypeMixedVTF`

Trans-free mirrors of the `SubtypeV.*` congruence combinators in
`BC/Proofs/Variance.lean`. These are the building blocks of the trans-free
declared-field-type transport `WfVariance.substDeclTF` below. -/

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.of_le {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SubtypeMixedVTFP D Δ G .circ Γ q τ τ') : SubtypeMixedVTFP D Δ G .circ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.of_reverse {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeMixedVTFP D Δ G .circ Γ p.reverse τ τ') : SubtypeMixedVTFP D Δ G .circ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.out_cov {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {τ τ' : Value}
    (h : SubtypeMixedVTFP D Δ G .circ Γ .covariant τ τ') : SubtypeMixedTFP D Δ G .circ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.out_contra {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {τ τ' : Value}
    (h : SubtypeMixedVTFP D Δ G .circ Γ .contravariant τ τ') : SubtypeMixedTFP D Δ G .circ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.out_inv {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {τ τ' : Value}
    (h : SubtypeMixedVTFP D Δ G .circ Γ .invariant τ τ') :
    SubtypeMixedTFP D Δ G .circ Γ ∅ τ τ' ∧ SubtypeMixedTFP D Δ G .circ Γ ∅ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.of_both {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeMixedTFP D Δ G .circ Γ ∅ τ τ') (h' : SubtypeMixedTFP D Δ G .circ Γ ∅ τ' τ) :
    SubtypeMixedVTFP D Δ G .circ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.refl_self {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {τ : Value} : SubtypeMixedVTFP D Δ G .circ Γ p τ τ :=
  SubtypeMixedVTFP.of_both (.refl rfl) (.refl rfl)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.botV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) :
    SubtypeMixedVTFP D Δ G .circ Γ p (.bot a) (.bot b) :=
  SubtypeMixedVTFP.of_both
    (.bot rfl rfl (Or.inl (.bot rfl)) (Compat.symm (Compat.bot rfl hc)))
    (.bot rfl rfl (Or.inl (.bot rfl)) (Compat.symm (Compat.bot rfl (Compat.symm hc))))

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.boxV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeMixedVTFP D Δ G .circ Γ p τ τ') :
    SubtypeMixedVTFP D Δ G .circ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.tupleV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeMixedVTFP D Δ G .circ Γ p τs[i] τs'[i]) :
    SubtypeMixedVTFP D Δ G .circ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.mutBorrowV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeMixedVTFP D Δ G .circ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeMixedVTFP D Δ G .circ Γ p τ_c τ'_c) :
    SubtypeMixedVTFP D Δ G .circ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov.of_empty_alpha)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra.of_empty_alpha)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1.of_empty_alpha)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2.of_empty_alpha)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.resLoanV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : SubtypeMixedVTFP D Δ G .circ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeMixedVTFP D Δ G .circ Γ p τ_c τ'_c) (hf : SubtypeMixedVTFP D Δ G .circ Γ p τ_f τ'_f) :
    SubtypeMixedVTFP D Δ G .circ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resLoan rfl rfl hα hβ hp.out_contra hc.out_cov.of_empty_alpha hf.out_cov)
  | contravariant => exact .contravariant (.resLoan rfl rfl hα hβ hp.out_cov hc.out_contra.of_empty_alpha hf.out_contra)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp.out_inv.2 hc.out_inv.1.of_empty_alpha hf.out_inv.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.out_inv.1 hc.out_inv.2.of_empty_alpha hf.out_inv.2)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.resBorrowV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SubtypeMixedVTFP D Δ G .circ Γ p τ_p τ'_p) (hf : SubtypeMixedVTFP D Δ G .circ Γ p.reverse τ_f τ'_f) :
    SubtypeMixedVTFP D Δ G .circ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov.of_empty_alpha hf.out_contra)
  | contravariant =>
      exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra.of_empty_alpha hf.out_cov)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1.of_empty_alpha hf.out_inv.2)
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2.of_empty_alpha hf.out_inv.1)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.shrBorrowV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeMixedV D Δ Γ G .circ p τ τ') :
    SubtypeMixedVTFP D Δ G .circ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.mutLoanV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeMixedVTFP D Δ G .circ Γ p τ τ') :
    SubtypeMixedVTFP D Δ G .circ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.shrLoanV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeMixedVTFP D Δ G .circ Γ p τ τ') :
    SubtypeMixedVTFP D Δ G .circ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  /- `Subtype-SharedLoan` recurses under the *target*'s shared loan, so its
     premise sits at `insert β ∅`; `SubtypeMixedTFP.of_empty_alpha` puts it there. -/
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.out_cov.of_empty_alpha)
  · exact .contravariant (.shrLoan rfl rfl hlft h.out_contra.of_empty_alpha)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.out_inv.1.of_empty_alpha)
      (.shrLoan rfl rfl hlft.2 h.out_inv.2.of_empty_alpha)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.adt {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMixedVTFP D Δ G .circ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SubtypeMixedVTFP D Δ G .circ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ (fun _ _ h => absurd rfl h))
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ (fun _ _ h => absurd rfl h))
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeMixedVTFP.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ (fun _ _ h => absurd rfl h))
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ (fun _ _ h => absurd rfl h))
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeMixedVTFP.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeMixedVTFP.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeMixedVTFP.of_le Variance.le_invariant (hτ j (by omega)))

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.consV {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeMixedVTFP D Δ G .circ Γ p υs[k] υs'[k]) :
    SubtypeMixedVTFP D Δ G .circ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.map_shape {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {ps : Nat → Variance} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMixedVTFP D Δ G .circ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toSubtypeV.toShape

/-! ### The mixed shared header

`SubstHdrSM` is the mixed counterpart of BC's `SubstHdr`: the well-formedness of the two
instantiations, the lifetime comparisons in `Γ`, and the type arguments compared by the
mixed shared subtyping at `G`. Mixed shared subtyping has a primitive transitivity, so the
directional transports of BC's header are a composition with the variance transport. -/

structure SubstHdrSM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime)
    (Γ : LLBCA.LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  wf : SubstWfOk D T_d Δ.toBC τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ.toLftCtx (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  tyV : VarSharedHypMixed D Δ Γ G T_d τs τs'

theorem SubstHdrSM.shape {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrSM D Δ G Γ T_d αs αs' τs τs') :
    τs.map Value.shape = τs'.map Value.shape :=
  hdr.wf.shape

theorem SubstHdrSM.compat {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrSM D Δ G Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Value.compat_substDecl hdr.wf hg

theorem SubstHdrSM.wfInst {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrSM D Δ G Γ T_d αs αs' τs τs')
    {g : Value} (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs τs hdr.wf.len hdr.wf.args hg.toL
    hdr.wf.closed (hg.closed g)

theorem SubstHdrSM.wfInst' {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrSM D Δ G Γ T_d αs αs' τs τs')
    {g : Value} (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ.toBC :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs' τs' hdr.wf.len' hdr.wf.args' hg.toL
    hdr.wf.closed' (hg.closed g)

theorem SubstHdrSM.lftAt {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ Γ' : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrSM D Δ G Γ T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ'.toLftCtx q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ.1)

/-- The header's shared variance transport, in any weakening. -/
theorem SubstHdrSM.transport {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ Γ' : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrSM D Δ G Γ T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D true p T_d f) :
    SharedSubtypeMixedV D Δ Γ' G .circ p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  ((hf.variance.substDeclSharedMixed) hdr.shape hdr.lft hdr.tyV hdr.wf hf.wf hf.arity
    hf.noEmpty).mono hΓ.1 hΓ.2

/-- Composing a mixed shared subtyping with the header's variance transport (mirror of
    BC's `SharedSubtype.substDeclTrans`, by the primitive transitivity). -/
theorem SubstHdrSM.sharedTrans {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrSM D Δ G Γ T_d αs αs' τs τs')
    {Γ₀ : LLBCA.LftCtx} {v₀ w₀ : Value} (d : SharedSubtypeMixed D Δ Γ₀ G .circ v₀ w₀)
    (hΓ : MLe G Γ Γ₀) {p : Variance} {f : Value} (hf : WfDeclTy D true p T_d f) :
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         SharedSubtypeMixed D Δ Γ₀ G .circ v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         SharedSubtypeMixed D Δ Γ₀ G .circ v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         SharedSubtypeMixed D Δ Γ₀ G .circ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         SharedSubtypeMixed D Δ Γ₀ G .circ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀) := by
  have ht := hdr.transport hΓ hf
  refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
  · subst he; exact .transRule d (ht.of_le hp).out_cov
  · subst he; exact .transRule d (ht.of_le hp).out_contra
  · subst he; exact .transRule (ht.of_le hp).out_cov d
  · subst he; exact .transRule (ht.of_le hp).out_contra d

private theorem WfVariance.substDeclTF {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        SubtypeMixedVTFP D Δ G .circ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      (∀ j (hj : j < T_d.typeVars.length),
        SharedSubtypeMixedV D Δ Γ G .circ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      shared = false →
      SubstWfOk D T_d Δ.toBC τs τs' →
      τ.WellFormed D T_d.boundTyVarCtx →
      τ.ArityOk D →
      τ.noEmptyLifetime →
      SubtypeMixedVTFP D Δ G .circ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  induction h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' _ _ _ ihp ihc ihf =>
    subst heq
    intro _ _ _ _ hs hα hτ hτsh hsh hok hw ha hne
    rw [Value.WellFormed.resLoan_iff] at hw
    simp only [Value.noEmptyLifetime] at hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact SubtypeMixedVTFP.resLoanV (hℓ.lftComp hα)
      (hℓ'.lftComp hα)
      (ihp hsh hs hα hτ hτsh hsh hok hw.2.2.1 ha.1 hne.2.2.1)
      (ihc hs hα hτ hτsh hsh hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
      (ihf hs hα hτ hτsh hsh hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @fnPtr _ _ _ _ n C fs f₀ βs heq hfr hfs hf₀ hC hCv _ _ =>
      /- The components of a function pointer are compared by the general
         transport (`WfVariance.substDecl`), and `SubtypeMixedTF-FnPtr` accepts any
         subtyping between function pointers. -/
      have hW : WfVariance D _ _ _ _ := .fnPtr heq hfr hfs hf₀ hC hCv
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hw ha hne
      have hV := (hW.substDeclMixed hsh) hs hα (fun j hj => (hτ j hj).toSubtypeV) hτsh hok hw
        ha hne
      simp only [Value.substDecl] at hV ⊢
      cases hV with
      | covariant h => exact .covariant (.fnPtr rfl rfl h)
      | contravariant h => exact .contravariant (.fnPtr rfl rfl h)
      | invariant h₁ h₂ => exact .invariant (.fnPtr rfl rfl h₁) (.fnPtr rfl rfl h₂)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' _ _ ihp ihf =>
    subst heq
    intro _ _ _ _ hs hα hτ hτsh hsh hok hw ha hne
    rw [Value.WellFormed.resBorrow_iff] at hw
    simp only [Value.noEmptyLifetime] at hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact SubtypeMixedVTFP.resBorrowV (hℓ.lftComp hα) (hℓ'.lftComp hα)
      (ihp hs hα hτ hτsh hsh hok hw.2.1 ha.1 hne.2.2.1)
      (ihf hs hα hτ hτsh hsh hok hw.2.2.1 ha.2 hne.2.2.2)
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact SubtypeMixedVTFP.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ _
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SubtypeMixedVTFP.botV (Value.compat_substDecl hok hwfτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact SubtypeMixedVTFP.of_le hle (hτ i hi)
  | @tuple _ _ _ _ vs heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ hne
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl]
      refine SubtypeMixedVTFP.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτ hτsh hsh hok (hwfτ vs[i] (List.getElem_mem hi'))
        (haτ.get i hi') (hne _ (List.getElem_mem hi'))
  | @box _ _ _ _ v₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ hne
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SubtypeMixedVTFP.boxV (ih hs hα hτ hτsh hsh hok hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ _ _ ihp ihc =>
    subst heq
    intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.mutBorrow_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact SubtypeMixedVTFP.mutBorrowV (hℓ.lftComp hα)
      (ihp hs hα hτ hτsh hsh hok hwfτ.2.1 haτ.1 hne.2.1)
      (ihc hs hα hτ hτsh hsh hok hwfτ.2.2.1 haτ.2 hne.2.2)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ hwf _ =>
    subst heq
    intro _ _ _ _ hs hα _ hτsh _ hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.shrBorrow_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact SubtypeMixedVTFP.shrBorrowV (hℓ.lftComp hα)
      (hwf.substDeclSharedMixed hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ _ ih =>
    subst heq
    intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.mutLoan_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact SubtypeMixedVTFP.mutLoanV (hℓ.lftComp hα) (ih hs hα hτ hτsh hsh hok hwfτ.1 haτ hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ _ ih =>
    subst heq
    intro _ _ _ _ hs hα hτ hτsh _ hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.shrLoan_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact SubtypeMixedVTFP.shrLoanV (hℓ.lftComp hα) (ih hs hα hτ hτsh rfl hok hwfτ.1 haτ hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq _ _ =>
      intro _ _ _ _ _ _ _ _ hsh _ _ _ _
      exact absurd hsh (by simp)
  | @adt shared p T_d _ U U_d as ts heq hd _ _ hlftarg _ ihf =>
      subst heq
      intro αs αs' τs τs' hs hα hτ hτsh hsh hok hwfτ haτ hne
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨_, _, _, haτ⟩ := haτ
      obtain ⟨_, hwfArgs, hαLC⟩ := hwfτ
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine SubtypeMixedVTFP.adt hd (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' hs hα hτ hτsh (by simp [hsh]) hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (haτ.get j hj') (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ _ heq _ ihf =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ hne
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨U_d, hd, hlend, haτs, haυs⟩ := haτ
      simp only [Value.substDecl]
      refine SubtypeMixedVTFP.consV (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok
          (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
      · intro k hk
        simp only [List.getElem_map]
        exact ihf k (by simpa using hk) hs hα hτ hτsh hsh hok
          (hwfτ.2.2 _ (List.getElem_mem (by simpa using hk)))
          (haυs.get k (by simpa using hk)) (hne.2 _ (List.getElem_mem (by simpa using hk)))

/-- Trans-free positional-to-binder bridge, mirror of `TypeDecl.tyArg_bridge`. -/
private theorem TypeDecl.tyArg_bridgeTF {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMixedVTFP D Δ G .circ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeMixedVTFP D Δ G .circ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) := by
  intro j hj
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SubtypeMixedVTFP.refl_self

/-- **The trans-free declared-field-type transport, positional form.**  Mirror of
    `TypeDecl.fieldTypes_subtype`, built from `WfVariance.substDeclTF`, so it
    stays entirely trans-free. This is what the `Cons-Adt`/`Adt-Struct`
    first-rule cases of `SubtypeMixedTFP.trans` compose with their own field IHs. -/
theorem TypeDecl.fieldTypes_subtypeMixedTF {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ.toBC τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMixedVTFP D Δ G .circ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SubtypeMixedTFP D Δ G .circ Γ ∅ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDeclTF hshape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα)
    (TypeDecl.tyArg_bridgeTF hcons.2.2.2.2.1 hlenτ hτ)
    (TypeDecl.tyArg_bridgeSharedMixed hcons.2.2.2.2.1 hlenτ (fun j hj =>
      (hτ j hj).toSubtypeV.toSharedV hok.decls (hok.args _ (List.getElem_mem hj))
        (hok.args' _ (List.getElem_mem (by omega))) (hok.closed _ (List.getElem_mem hj))
        (hok.closed' _ (List.getElem_mem (by omega)))))
    rfl hok hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

/-! ### The fused trans-free substitution transport

`SubtypeMixedTFP.substDeclTrans` composes an ADT header's variance transport onto one
side of an arbitrary partner derivation, by structural recursion on the
*partner*. It is the trans-free twin of `Subtype.substDeclTrans`
(`BC/Proofs/SubtypeTransport.lean`), but — mirroring `SharedSubtype.substDeclTrans`
(`BC/Proofs/VarianceTransport.lean`) — carries only the four directional clauses,
never the two-instantiation second component. It **never** calls
`SubtypeMixedTFP.trans`, so the `Subtype-Adt` cross-instantiation sub-branches close
without circularity.

`SubstHdrMTF` is the header bundle it recurses under: the shared `SubstHdr` (reused
for the `Subtype-SharedBorrow` inner, and for `Compat`/shape/well-formedness

    `SubtypeMixedTF` type-argument transports. -/
structure SubstHdrMTF (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime) (Γ : LLBCA.LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  shared : SubstHdrSM D Δ G Γ T_d αs αs' τs τs'
  /- The raw type-argument comparison at binder position `j`. -/
  tyV : ∀ j (hj : j < T_d.typeVars.length),
    SubtypeMixedVTFP D Δ G .circ Γ (T_d.typeVars[j]).variance (tyDTF T_d τs j hj) (tyDTF T_d τs' j hj)
  /- The compositions produce derivations between values closed outside
     their layout annotations, as the forgettability premises need. -/
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
      w.Closed → (tyDTF T_d τs' j hj).Closed →
      SubtypeMixedTFP D Δ G .circ Γ' Α w (tyDTF T_d τs j hj) →
      SubtypeMixedTFP D Δ G .circ Γ' Α w (tyDTF T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
      w.Closed → (tyDTF T_d τs j hj).Closed →
      SubtypeMixedTFP D Δ G .circ Γ' Α w (tyDTF T_d τs' j hj) →
      SubtypeMixedTFP D Δ G .circ Γ' Α w (tyDTF T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
      (tyDTF T_d τs j hj).Closed → w.Closed →
      SubtypeMixedTFP D Δ G .circ Γ' Α (tyDTF T_d τs' j hj) w →
      SubtypeMixedTFP D Δ G .circ Γ' Α (tyDTF T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
      (tyDTF T_d τs' j hj).Closed → w.Closed →
      SubtypeMixedTFP D Δ G .circ Γ' Α (tyDTF T_d τs j hj) w →
      SubtypeMixedTFP D Δ G .circ Γ' Α (tyDTF T_d τs' j hj) w

/-- The header's lifetime comparison at binder position `i`. -/
private theorem SubstHdrMTF.lftAt {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMTF D Δ G Γ T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  hdr.shared.lftAt hΓ hi hq

/-- The two instantiations of any well-formed declared type are compatible. -/
private theorem SubstHdrMTF.compat {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMTF D Δ G Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.shared.compat hg

/-- Either instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrMTF.wfInst {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMTF D Δ G Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
  hdr.shared.wfInst hg

/-- The second instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrMTF.wfInst' {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMTF D Δ G Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ.toBC :=
  hdr.shared.wfInst' hg

/-- The header's own variance transport: the two instantiations of a
    well-varianced declared type are related at the polarity `p`. This is
    `WfVariance.substDeclTF` fed the header premises. -/
private theorem SubstHdrMTF.transport {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMTF D Δ G Γ T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D false p T_d f) :
    SubtypeMixedVTFP D Δ G .circ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.substDeclTF hdr.shared.shape
    (fun l hl => (hdr.shared.lft l hl).mono hΓ.1)
    (fun j hj => (hdr.tyV j hj).mono hΓ)
    (fun j hj => (hdr.shared.tyV j hj).mono hΓ.1 hΓ.2)
    rfl hdr.shared.wf hf.wf hf.arity hf.noEmpty

/-- The `f = .var a` case of the transport: no recursion, the composed header
    hypotheses are exactly the four statements. -/
private theorem SubstHdrMTF.varTrans {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ Γ' : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMTF D Δ G Γ T_d αs αs' τs τs') (hΓ : MLe G Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D false p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : SubtypeMixedTFP D Δ G .circ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       v.Closed → ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
       SubtypeMixedTFP D Δ G .circ Γ' Α v ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       v.Closed → ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
       SubtypeMixedTFP D Δ G .circ Γ' Α v ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
       SubtypeMixedTFP D Δ G .circ Γ' Α ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
       SubtypeMixedTFP D Δ G .circ Γ' Α ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d (βs.map LftVar.ofOpt) ρs = tyDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he hl hl' => hdr.post i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d),
        fun hp he hl hl' => hdr.postRev i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d),
        fun hp he hl hl' => hdr.pre i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d),
        fun hp he hl hl' => hdr.preRev i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- **Building the trans-free header from positional premises**, mirror of
    `SubstHdr.ofPositional`: the four directional transports are supplied at the
    argument positions and lifted to binder positions; out-of-range positions
    receive `.var` on both sides where all four transports are the identity. -/
private theorem SubstHdrMTF.ofPositional {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (shared : SubstHdrSM D Δ G Γ T_d αs αs' τs τs')
    (hlenτ : τs.length = τs'.length)
    (htyV : ∀ j (hj : j < τs.length),
      SubtypeMixedVTFP D Δ G .circ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
        w.Closed → (τs'[j]'(by omega)).Closed →
        SubtypeMixedTFP D Δ G .circ Γ' Α w τs[j] → SubtypeMixedTFP D Δ G .circ Γ' Α w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
        w.Closed → τs[j].Closed →
        SubtypeMixedTFP D Δ G .circ Γ' Α w (τs'[j]'(by omega)) → SubtypeMixedTFP D Δ G .circ Γ' Α w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
        τs[j].Closed → w.Closed →
        SubtypeMixedTFP D Δ G .circ Γ' Α (τs'[j]'(by omega)) w → SubtypeMixedTFP D Δ G .circ Γ' Α τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LLBCA.LftCtx} {Α : LftSet} {w : Value}, MLe G Γ Γ' →
        (τs'[j]'(by omega)).Closed → w.Closed →
        SubtypeMixedTFP D Δ G .circ Γ' Α τs[j] w → SubtypeMixedTFP D Δ G .circ Γ' Α (τs'[j]'(by omega)) w) :
    SubstHdrMTF D Δ G Γ T_d αs αs' τs τs' := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDTF T_d τs j hj = τs[j] ∧ tyDTF T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyDTF T_d τs j hj = tyDTF T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨shared, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1, (hin j hj hlt).2, hvar j hj hlt]
      exact htyV j hlt
    · rw [← hout j hj hlt]
      exact SubtypeMixedVTFP.refl_self
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).2] at hl'
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).1] at hl'
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).1] at hl
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).2] at hl
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [← hout j hj hlt]; exact h


theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.fwd {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {q : Variance}
    {a b : Value} (h : SubtypeMixedVTFP D Δ G .circ Γ q a b) (hq : Variance.covariant ≤ q) :
    SubtypeMixed D Δ Γ G .circ ∅ a b := by
  cases h with
  | covariant h₀ => exact h₀.toSubtype
  | contravariant _ => exact absurd hq Variance.covariant_not_le_contravariant
  | invariant h₀ _ => exact h₀.toSubtype

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.bwd {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {q : Variance}
    {a b : Value} (h : SubtypeMixedVTFP D Δ G .circ Γ q a b) (hq : Variance.contravariant ≤ q) :
    SubtypeMixed D Δ Γ G .circ ∅ b a := by
  cases h with
  | covariant _ => exact absurd hq Variance.contravariant_not_le_covariant
  | contravariant h₀ => exact h₀.toSubtype
  | invariant _ h₁ => exact h₁.toSubtype


theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.substDeclTrans {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} (hD : D.WellFormed)
    {Γ : LLBCA.LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrMTF D Δ G Γ T_d αs αs' τs τs')
    {Γ₀ : LLBCA.LftCtx} {Α : LftSet} {v₀ w₀ : Value} (d : SubtypeMixedTFP D Δ G .circ Γ₀ Α v₀ w₀) :
    MLe G Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         v₀.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         SubtypeMixedTFP D Δ G .circ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         v₀.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         SubtypeMixedTFP D Δ G .circ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w₀.Closed →
         SubtypeMixedTFP D Δ G .circ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w₀.Closed →
         SubtypeMixedTFP D Δ G .circ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀) := by
  refine SubtypeMixedTFP.rec
    (motive_1 := fun Γ' Α v w _ =>
      MLe G Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (.covariant ≤ p → w = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
           SubtypeMixedTFP D Δ G .circ Γ' Α v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
        (.contravariant ≤ p → w = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
           SubtypeMixedTFP D Δ G .circ Γ' Α v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (.covariant ≤ p → v = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
           SubtypeMixedTFP D Δ G .circ Γ' Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
        (.contravariant ≤ p → v = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
           SubtypeMixedTFP D Δ G .circ Γ' Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w))
    (motive_2 := fun Γ' q a b _ =>
      MLe G Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (q ≤ p → b = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           a.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
           SubtypeMixedVTFP D Δ G .circ Γ' q a (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
        (q.reverse ≤ p → b = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           a.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
           SubtypeMixedVTFP D Δ G .circ Γ' q a (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (q ≤ p → a = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → b.Closed →
           SubtypeMixedVTFP D Δ G .circ Γ' q (f.substDecl T_d (αs.map LftVar.ofOpt) τs) b) ∧
        (q.reverse ≤ p → a = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → b.Closed →
           SubtypeMixedVTFP D Δ G .circ Γ' q (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') b))
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant d
  case fnPtr =>
      intro Γ' Α v w _ _ _ _ _ _ _ _ he₀ he₁ h hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α v w := .fnPtr he₀ he₁ h
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | fnPtr m C fs f₀ =>
          have tr := hdr.transport hΓ hf
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (LLBCA.SubtypeMixed.transRule h (tr.fwd hp))
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (LLBCA.SubtypeMixed.transRule h (tr.bwd hp))
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (LLBCA.SubtypeMixed.transRule (tr.fwd hp) h)
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (LLBCA.SubtypeMixed.transRule (tr.bwd hp) h)
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicLeft =>
      intro Γ' Α v w s l he hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α v w := .symbolicLeft he hs
      refine ⟨fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).1 hp hw (by lcv_close) (by lcv_close)),
        fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).2.1 hp hw (by lcv_close) (by lcv_close)), ?_⟩
      subst he
      cases f with
      | var a => exact (hdr.varTrans hΓ hf d).2.2
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case literalValue =>
      intro Γ' Α v w lit he₀ he₁ hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α v w := .literalValue he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d⟩
      | symbolic s l => exact hf.variance.staticHead.elim
      | ifThenElse s f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicElim =>
      intro Γ' Α v w s l he₀ he₁ hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α v w := .symbolicElim he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l' =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            (fun _ he => by cases he), (fun _ he => by cases he)⟩
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicSubtype =>
      intro Γ' Α v w s l l' he₀ he₁ hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α v w := .symbolicSubtype he₀ he₁ hs
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l'' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case ifThenElse =>
      intro Γ' Α v w τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ hs₀ hs₁ ih₀ ih₁ hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α v w := .ifThenElse he₀ he₁ hs₀ hs₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case resLoanLeft =>
      intro Γ' Α₀ v w α β τp τc τf e he hpc₀ hcf₀ hsub hce hguard hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .resLoanLeft he hpc₀ hcf₀ hsub hce hguard hs
      subst he
      have hpre :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D false p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance,
                Value.WellFormed.mutLoan_iff.mpr ⟨hgf.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.lftScoped x)⟩
            have hpc := (Value.WellFormed.resLoan_iff.mp hf.wf).1
            have hcf := hpc.symm.trans (Value.WellFormed.resLoan_iff.mp hf.wf).2.1
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toSubtypeV.of_le hp).out_cov
              have hpv := ((hdr.transport hΓ hgp).toSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_contra
              apply SubtypeMixedTFP.resLoanLeft rfl
                (hdr.shared.wf.compatSub₀ hpc hgp.wf hgc.wf) (hdr.shared.wf.compatSub₀ hcf hgc.wf hgf.wf)
                (SubtypeMixed.transRule hcv.of_empty_alpha (hsub.retarget_alpha
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst hgc.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toSubtypeV.of_le hp).out_contra
              have hpv := ((hdr.transport hΓ hgp).toSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_cov
              apply SubtypeMixedTFP.resLoanLeft rfl
                ((by first | exact hdr.shared.wf.compatSub₀ hpc hgp.wf hgc.wf | exact hdr.shared.wf.compatSub₁ hpc hgp.wf hgc.wf)) ((by first | exact hdr.shared.wf.compatSub₀ hcf hgc.wf hgf.wf | exact hdr.shared.wf.compatSub₁ hcf hgc.wf hgf.wf))
                (SubtypeMixed.transRule hcv.of_empty_alpha (hsub.retarget_alpha
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst' hgc.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).1 hp he
          (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).2.1 hp he
            (by lcv_close) (by lcv_close)), hpre⟩
  case resBorrowLeft =>
      intro Γ' Α₀ v w α β τp τf he hd hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .resBorrowLeft he hd hs
      subst he
      have hpre :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Value.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D false p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance hgp.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty, hgp.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.lftScoped x hx
                  · exact hgp.lftScoped x hx⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeMixedTFP.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hmb).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeMixedTFP.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hmb).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), hpre⟩
  case resLoanRight =>
      intro Γ' Α₀ v w α β τp τc τf he hd hpc hcf hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .resLoanRight he hd hpc hcf hs
      subst he
      have hpost :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D false p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance,
                Value.WellFormed.mutLoan_iff.mpr ⟨hgf.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.lftScoped x)⟩
            have hw := Value.WellFormed.resLoan_iff.mp hf.wf
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeMixedTFP.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact (by first | exact hdr.shared.wf.compatSub₀ hw.1 hgp.wf hgc.wf | exact hdr.shared.wf.compatSub₁ hw.1 hgp.wf hgc.wf)
              · exact (by first | exact hdr.shared.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf | exact hdr.shared.wf.compatSub₁ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf)
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeMixedTFP.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact hdr.shared.wf.compatSub₀ hw.1 hgp.wf hgc.wf
              · exact hdr.shared.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  case resBorrowRight =>
      intro Γ' Α₀ v w α β τp τf he hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .resBorrowRight he hs
      subst he
      have hpost :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SubtypeMixedTFP D Δ G .circ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Value.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D false p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance hgp.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty, hgp.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.lftScoped x hx
                  · exact hgp.lftScoped x hx⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeMixedTFP.resBorrowRight rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                (ih hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeMixedTFP.resBorrowRight rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                (ih hΓ hmb).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  case resLoan =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τc τ'c τf τ'f
        he0 he1 hα hβ hp hc hff ihp ihc ihf hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .resLoan he0 he1 hα hβ hp hc hff
      subst he0; subst he1
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              ((ihc hΓ hgc).1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).1 hpol hef
                  (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              ((ihc hΓ hgc).2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.1 hpol hef
                  (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.1 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.1 hpol hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.2 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.2 hpol hef (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case resBorrow =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τf τ'f
        he0 he1 hα hβ hp hff ihp ihf hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .resBorrow he0 he1 hα hβ hp hff
      subst he0; subst he1
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.2 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.1 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.2 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case refl =>
      intro Γ' Α₀ v w he₀ hΓ p f hf
      subst he₀
      exact ⟨fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha⟩
  case mutBorrow =>
      intro Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur ihp ihc hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur
      subst he0; subst he1
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (by subst hβ; exact hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).1 hp hgce (by lcv_close) (by lcv_close))
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (by subst hβ; exact hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.1 hp hgce (by lcv_close) (by lcv_close))
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.1 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcov hp)))
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.2 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcon hp)))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrBorrow =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hss hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .shrBorrow he0 he1 hle hss
      subst he0; subst he1
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hst := SubstHdrSM.sharedTrans hdr.shared hss hΓ hg
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (by subst hβ; exact hle)) (hst.1 hp hge)
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (by subst hβ; exact hle)) (hst.2.1 hp hge)
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcov hp)) (hst.2.2.1 hp hge)
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcon hp)) (hst.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case mutLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hfwd hp))
                ((ih hΓ hg).1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hbwd hp))
                ((ih hΓ hg).2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.2 hp hge (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .shrLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hfwd hp))
              (((ih hΓ hg).1 hp hge (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.refl hβ) (hfwd hp)))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hbwd hp))
              (((ih hΓ hg).2.1 hp hge (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans
                  (LftLe.refl hβ) (hbwd hp)))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.2 hp hge (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source keeps its shared loan and
         `Subtype-SharedLoan-Subsumed` is re-applied at the transported source
         lifetime, which is still below the same witness `β? ∈ Α`. -/
      intro Γ' Α₀ v w α β τ τ' he0 he1 hmem hle hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .shrLoanSubsumed he0 he1 hmem hle hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).2.1 hp he (by lcv_close)
            (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (by subst hα; exact hle))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (by subst hα; exact hle))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case box =>
      intro Γ' Α₀ v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he) (by lcv_close) (by lcv_close))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case tuple =>
      intro Γ' Α₀ v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case bot =>
      intro Γ' Α₀ v w τ τb he0 he1 hforget hcompat hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .bot he0 he1 hforget hcompat
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .bot rfl rfl
          (Or.inl <| LLBCA.ForgettableMixed.of_subtype hD (hdr.wfInst hf.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget.circ))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.wf).symm)),
        fun hp he hlv hlw => .bot rfl rfl
          (Or.inl <| LLBCA.ForgettableMixed.of_subtype hD (hdr.wfInst' hf.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget.circ))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.wf))⟩
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl (Or.inl hforget.circ)
              (Compat.trans ((hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)).symm) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl (Or.inl hforget.circ)
              (Compat.trans (hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
  case mutLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case shrLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case mutLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs hforget ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .mutLoanRight he0 he1 hs hforget
      subst he0; subst he1
      have hkill : MLe G Γ (Γ'.kill α) := MLe.trans hΓ (MLe.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he (by lcv_close) (by lcv_close))
          (Or.inl <| LLBCA.ForgettableMixed.of_subtype hD (hdr.wfInst hf.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget.circ)),
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he (by lcv_close) (by lcv_close))
          (Or.inl <| LLBCA.ForgettableMixed.of_subtype hD (hdr.wfInst' hf.wf) hlv
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget.circ))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1 hp hτ' (by lcv_close) (by lcv_close)).mono (MLe.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              (Or.inl hforget.circ)
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).2.1 hp hτ' (by lcv_close) (by lcv_close)).mono (MLe.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              (Or.inl hforget.circ)
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case mutLoanSame =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .mutLoanSame he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).2.1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case shrLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1 hp hτ' (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).2.1 hp hτ' (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case adt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv hbc ihv hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv hbc
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          obtain ⟨⟨U'_d, hdU', _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.wf
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hdU'
          have hcl' : ∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
              cs[i] = some (T_d.lifetimes[l]).name ∧
                p.compose (U'_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance := by
            intro i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
            exact ⟨l, hl, LftVar.ofOpt_inj.mp (by
              simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli), hle⟩
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ (fun _ _ h => absurd rfl h)
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ (fun _ _ h => absurd rfl h)
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ (fun _ _ h => absurd rfl h)
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map])
                (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ (fun _ _ h => absurd rfl h)
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map])
                (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case cons =>
      intro Γ' Α₀ v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus ihus hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w := .cons he0 he1 hlenσ hcompat hlenu hus
      subst he0; subst he1
      cases f with
      | cons U' n' gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case consAdt =>
      intro Γ' Α₀ v w U U_d n bs' σs σs' us tf he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus
        ihus hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w :=
        .consAdt he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).1 hp ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).2.1 hp ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case adtStruct =>
      intro Γ' Α₀ v w U U_d bs σs σs' us tf he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus
        ihus hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w :=
        .adtStruct he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTy.fieldType_false hD hd hf hk)).2.2.1 hp ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTy.fieldType_false hD hd hf hk)).2.2.2 hp ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Value.substDecl] at he
  case adtStructAdt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus
        ihus hΓ p f hf
      have d : SubtypeMixedTFP D Δ G .circ Γ' Α₀ v w :=
        .adtStructAdt he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs'))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).2.2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).2.2.2 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case adtVia =>
    intro _ _ _ _ _ _ _ _ _ _ hne
    exact absurd rfl hne
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he hlv hlw => .covariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close))⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).1 (hco hp) he (by lcv_close)
          (by lcv_close)) ((ih₁ hΓ hf).2.2.2 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close))
            ((ih₁ hΓ hf).2.2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).1 (hco hp) he (by lcv_close) (by lcv_close))⟩


/- The distinguished height bounds the derivation whose two-sided cut property
   is being proved. Partners are unrestricted only in the induction hypothesis
   for strictly smaller distinguished heights. -/
def MTFHeightComposable (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime) (ε : LLBCA.Polarity) (n : Nat) : Prop :=
  ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {a b : Value},
    SubtypeMTFHeight D Δ G ε n Γ Α a b →
    (a.WellFormedL D Δ.toBC → ∀ {c : Value}, a.Closed → c.Closed →
      SubtypeMixedTFP D Δ G ε Γ Α b c → SubtypeMixedTFP D Δ G ε Γ Α a c) ∧
    (b.WellFormedL D Δ.toBC → ∀ {c : Value}, c.Closed → b.Closed →
      SubtypeMixedTFP D Δ G ε Γ Α c a → SubtypeMixedTFP D Δ G ε Γ Α c b)

private theorem SubtypeVMTFHeight.comp_of_smaller {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {n k : Nat} (ih : ∀ m < n, MTFHeightComposable D Δ G .circ m)
    {Γ : LLBCA.LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVMTFHeight D Δ G .circ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ.toBC) (hwb : b.WellFormedL D Δ.toBC) :
    SubtypeMixedVTFP.Comp D Δ G Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
  | contravariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq Γ' Α z hΓ hlb hlz haz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq Γ' Α z hΓ hlb hlz haz
      exact (ih _ (by omega) (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact (ih _ (by omega) (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hlw hla hwb'

private theorem SubtypeVMTFHeight.erase {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {n : Nat} {Γ : LLBCA.LftCtx} {p : Variance} {a b : Value}
    (h : SubtypeVMTFHeight D Δ G ε n Γ p a b) : SubtypeMixedVTFP D Δ G ε Γ p a b := by
  cases h with
  | covariant h => exact .covariant h.erase
  | contravariant h => exact .contravariant h.erase
  | invariant h h' => exact .invariant h.erase h'.erase

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedVTFP.compat {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeMixedVTFP D Δ G ε Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormedL D Δ.toBC) (hc : a.Closed := by lcv_close) :
    Compat D a b := by
  cases h with
  | covariant h => exact SubtypeMixedTFP.toCompat hD h hw
  | contravariant h => exact (SubtypeMixedTFP.toCompat_target hD h hw).symm
  | invariant h h' => exact SubtypeMixedTFP.toCompat hD h hw

/-- The type arguments of two closed ADT endpoints are closed, as the
    `SubstWfOk.closed`/`closed'` fields ask. -/

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.adt_args_wf {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeMixedVTFP D Δ G .circ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstWfOk D T_d Δ.toBC τs τs' := by
  have hsub : SubtypeMixed D Δ Γ G .circ ∅ (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') :=
    .adt rfl rfl hd hlenα hlenτ hα (fun j hj => (ht j hj).toSubtypeV) (fun _ _ h => absurd rfl h)
  have hw' := (hsub.wellFormedL_iff hD hc).mp hw
  have hc' := (hsub.closed_iff hD).mp hc
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  obtain ⟨⟨T₁, hd₁, _, hn₁⟩, hb⟩ := Value.WellFormedL.adt_iff.mp hw'
  obtain rfl := hd.unique hd₁
  have hcl := Value.WellFormedL.adt_args_closed hc hc'
  exact ⟨hD, hn₀, hn₁, ha, hb, SubtypeMixedVTFP.map_shape hlenτ ht, hcl.1, hcl.2⟩

theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.adt_fields {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {Γ : LLBCA.LftCtx} {Α : LftSet} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeMixedVTFP D Δ G .circ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (i k : Nat) (hk : k < (T_d.fieldTypes i αs τs).length)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubtypeMixedTFP D Δ G .circ Γ Α (T_d.fieldTypes i αs τs)[k]
      ((T_d.fieldTypes i αs' τs')[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  (TypeDecl.fieldTypes_subtypeMixedTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd) (SubtypeMixedTFP.adt_args_wf hD hd hw hlenα hα hlenτ ht)
    hlenα hα hlenτ ht k hk).of_empty_alpha

private theorem SubstHdrMTF.of_smaller {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, MTFHeightComposable D Δ G .circ m)
    (hk : k < n) {Γ : LLBCA.LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVMTFHeight D Δ G .circ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstHdrMTF D Δ G Γ T_d αs αs' τs τs' := by
  have ht : ∀ j (hj : j < τs.length),
      SubtypeMixedVTFP D Δ G .circ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).erase
  have hok := SubtypeMixedTFP.adt_args_wf hD hd hw hlenα hα hlenτ ht
  have hc : ∀ j (hj : j < τs.length),
      SubtypeMixedVTFP.Comp D Δ G Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).comp_of_smaller ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  have shared : SubstHdrSM D Δ G Γ T_d αs αs' τs τs' :=
    ⟨hok, TypeDecl.lftArg_bridge (hD.consistent hd).2.2.2.1 hlenα hα,
      TypeDecl.tyArg_bridgeSharedMixed (hD.consistent hd).2.2.2.2.1 hlenτ (fun j hj =>
        (ht j hj).toSubtypeV.toSharedV hD (hok.args _ (List.getElem_mem hj))
          (hok.args' _ (List.getElem_mem (by omega))) (hok.closed _ (List.getElem_mem hj))
          (hok.closed' _ (List.getElem_mem (by omega))))⟩
  exact SubstHdrMTF.ofPositional (hD.consistent hd).2.2.2.2.1 shared hlenτ ht
    (fun j hj => (hc j hj).2.1) (fun j hj => (hc j hj).2.2.2)
    (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2.2.1)


theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.adt_comp_of_smaller {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, MTFHeightComposable D Δ G .circ m)
    (hk : k < n) {Γ : LLBCA.LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVMTFHeight D Δ G .circ k Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubtypeMixedVTFP.Comp D Δ G Γ .covariant (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  simp only [List.length_map] at hnα
  have hf := TypeDecl.headerTemplate_wf hd
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' Α z hΓ hla hlz hz
    have hdr := SubstHdrMTF.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
      (by rw [he₀]; exact hla) hlz
    simpa only [he₀] using ht
  · intro hq Γ' Α w hΓ hlw hlb hw'
    have hdr := SubstHdrMTF.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm hlw
      (by rw [he₁]; exact hlb)
    simpa only [he₁] using ht
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)


/- Focus selects the original certificate whose height is primary. The `small`
   callbacks compose a strictly smaller distinguished certificate with any
   finite partner. A manufactured field transport may therefore enlarge only
   the secondary component. Swapping mutable promises also flips focus.
   Ordinary wrapper commutations decrease one input and preserve the other. -/
set_option maxHeartbeats 2000000 in
private theorem SubtypeMTFHeight.cut {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} (hD : D.WellFormed)
    {n m : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {a b c : Value}
    (h₀ : SubtypeMTFHeight D Δ G ε n Γ Α a b) (h₁ : SubtypeMTFHeight D Δ G ε m Γ Α b c)
    (hw : a.WellFormedL D Δ.toBC) (focus : Bool)
    (hlA : a.Closed := by lcv_close) (hlC : c.Closed := by lcv_close) :
    SubtypeMixedTFP D Δ G ε Γ Α a c := by
  have hlB : b.Closed := (h₀.erase.closed_iff hD).mp hlA
  have small : ∀ k < (if focus then n else m), MTFHeightComposable D Δ G ε k := by
    intro k hk Γ' Α' x y hx
    constructor
    · intro hwx z hlx hlz hyz
      obtain ⟨r, hz⟩ := hyz.hasHeight
      exact SubtypeMTFHeight.cut hD hx hz hwx true hlx hlz
    · intro hwy z hlz hly hzx
      obtain ⟨r, hz⟩ := hzx.hasHeight
      have hwx := (hx.erase.wellFormedL_iff hD).mpr hwy
      have hwz := (hzx.wellFormedL_iff hD).mpr hwx
      exact SubtypeMTFHeight.cut hD hz hx hwz false hlz hly
  have hright := h₁
  cases h₁ with
  | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
      exact .adtVia hne
        (SubtypeMTFHeight.cut hD h₀ y hw focus hlA ((y.erase.closed_iff hD).mp hlB))
        hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc z.erase
  | symbolicLeft he h =>
      subst he
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ (SubtypeMTFHeight.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicElim he₀ he₁ =>
      subst he₀; subst he₁
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ g.erase
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicSubtype he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he g =>
          cases he
          exact .symbolicSubtype he₀ he₁ (SubtypeMTFHeight.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | literalValue he₀ he₁ =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | refl he => subst he; exact hright.erase
      | literalValue he₀ he =>
          rename_i lit
          cases lit with
          | bool b => simp [Literal.Val.toType, Literal.Val.ty] at he
          | u32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
          | i32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
      | symbolicElim he₀ he =>
          cases he
          exact .symbolicLeft he₀ (.literalValue rfl he₁)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | symbolicSubtype _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | ifThenElse he₀ he₁ h₀' h₁' =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | refl he => subst he; exact hright.erase
      | ifThenElse he₀ he g₀ g₁ =>
          cases he
          subst he₀
          have hr := Value.WellFormedL.ifThenElse_iff.mp hw
          exact .ifThenElse rfl he₁
            (SubtypeMTFHeight.cut hD g₀ h₀' hr.2.1 focus)
            (SubtypeMTFHeight.cut hD g₁ h₁' hr.2.2 focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoanRight he hd hpc hcf g =>
      exact .resLoanRight he hd hpc hcf (SubtypeMTFHeight.cut hD h₀ g hw focus)
  | resBorrowRight he g =>
      exact .resBorrowRight he (SubtypeMTFHeight.cut hD h₀ g hw focus)
  | resLoanLeft he hpc₀ hcf₀ hsub hce hguard h =>
      subst he
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he hα hβ gp gc gf =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resLoan_iff.mp hw
          have gc' := gc.erase.toSubtype
          refine .resLoanLeft rfl hr.1 (hr.1.symm.trans hr.2.1)
            (SubtypeMixed.transRule gc' (hsub.retarget_alpha_pol (AlphaRetarget.filterLe_le hα)))
            ((gc'.pkill.toCompatRec hD hr.2.2.2.1).trans hce) (hguard.guardPre gp.erase.toSubtype)
            (SubtypeMTFHeight.cut hD (.mutLoan rfl rfl hβ gf) h
              (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) focus)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_free
          exact SubtypeMTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrowLeft he hd h =>
      subst he
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he hα hβ gp gf =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl (LftDead.leDead hd hα)
            (SubtypeMTFHeight.cut hD
              (.mutBorrow rfl rfl hβ gf gp) h
              (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | resBorrowRight he g =>
          injection he
          subst_free
          exact SubtypeMTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoan he₀ he₁ hα hβ hp hc hf =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he gα gβ gp gc gf =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resLoan_iff.mp hw
          have hz := Value.WellFormedL.resLoan_iff.mp hfinal
          exact .resLoan rfl rfl (.trans hα gα) (.trans gβ hβ)
            (SubtypeMTFHeight.cut hD hp gp hz.2.2.1 (!focus))
            (SubtypeMTFHeight.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le gα))
              hr.2.2.2.1 focus)
            (SubtypeMTFHeight.cut hD gf hf hr.2.2.2.2 focus)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_free
          have hz := Value.WellFormedL.resLoan_iff.mp hfinal
          exact .resLoanRight rfl (LftDead.leDead hd hα) hz.1 (hz.1.symm.trans hz.2.1)
            (SubtypeMTFHeight.cut hD g (.mutLoan rfl rfl hβ hf) hw focus)
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrow he₀ he₁ hα hβ hp hf =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he gα gβ gp gf =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          have hz := Value.WellFormedL.resBorrow_iff.mp hfinal
          exact .resBorrow rfl rfl (.trans gα hα) (.trans hβ gβ)
            (SubtypeMTFHeight.cut hD gp (hp.retarget (AlphaRetarget.filterLe_le gβ)) hr.2.1 focus)
            (SubtypeMTFHeight.cut hD hf gf hz.2.2 (!focus))
      | resBorrowRight he g =>
          injection he
          subst_free
          exact .resBorrowRight rfl
            (SubtypeMTFHeight.cut hD g (.mutBorrow rfl rfl hβ hf hp) hw focus)
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | refl he =>
      subst he
      exact h₀.erase
  | mutBorrow he₀ he₁ hle hp hc =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have right : SubtypeMixedTFP D Δ G ε Γ Α b c := .mutBorrow he₀ he₁ hle hp.erase hc.erase
      have hfinal := (right.wellFormedL_iff hD).mp hmid
      have hcompat := right.toCompat hD hmid
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow he₀ he hl gp gc =>
          injection he
          subst_free
          exact .mutBorrow rfl rfl (LftLe.trans hle hl)
            (SubtypeMTFHeight.cut hD hp gp (Value.WellFormedL.mutBorrow_iff.mp hfinal).2.1 (!focus))
            (SubtypeMTFHeight.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le hl))
              (Value.WellFormedL.mutBorrow_iff.mp hw).2.2 focus)
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrBorrow he₀ he₁ hle hs =>
      have right : SubtypeMixedTFP D Δ G ε Γ Α b c := .shrBorrow he₀ he₁ hle hs
      have hcompat := right.toCompat hD ((h₀.erase.wellFormedL_iff hD).mp hw)
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow he₀ he hl g =>
          injection he
          subst_free
          exact .shrBorrow rfl rfl (LftLe.trans hle hl) (.transRule g hs)
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          injection he
          subst_free
          exact .mutLoan rfl rfl (LftLe.trans hl hle)
            (SubtypeMTFHeight.cut hD g h (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          injection he
          subst_free
          exact .mutLoanRight rfl rfl
            (SubtypeMTFHeight.cut hD
              (g.transport (Nat.le_refl _) (MLe.kill_le hle) AlphaRetarget.same)
              (h.transport (Nat.le_refl _) (MLe.kill_self Γ _) AlphaRetarget.same)
              hw focus) (hf.trans_right hright.erase.toSubtype)
      | mutLoanSame he₀ he g =>
          injection he
          subst_free
          exact .mutLoanSame rfl rfl (SubtypeMTFHeight.cut hD g h hw focus)
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoan rfl rfl (LftLe.trans hl hle)
            (SubtypeMTFHeight.cut hD
              (g.transport (Nat.le_refl _) (MLe.refl Γ) (AlphaRetarget.same.insert_le hle))
              h (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact .shrLoanRight rfl rfl
            (SubtypeMTFHeight.cut hD
              (g.transport (Nat.le_refl _) (MLe.refl Γ) (AlphaRetarget.same.insert_le hle))
              h hw focus)
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoanSubsumed he₀ he₁ hm hle h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanSubsumed rfl he₁ hm hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoanSubsumed rfl rfl hm (LftLe.trans hl hle)
            (SubtypeMTFHeight.cut hD
              (g.transport (Nat.le_refl _) (MLe.refl Γ)
                (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
              h (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm' hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm' hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact SubtypeMTFHeight.cut hD
            (g.transport (Nat.le_refl _) (MLe.refl Γ)
              (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | box he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .box rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (SubtypeMTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box he₀ he g =>
          cases he
          subst he₀
          exact .box rfl he₁
            (SubtypeMTFHeight.cut hD g h (Value.WellFormedL.box_iff.mp hw) focus)
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | tuple he₀ he₁ hlen h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .tuple rfl he₁ hlen (fun i hi => (h i hi).erase)
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple he₀ he hn g =>
          cases he
          subst he₀
          exact .tuple rfl he₁ (hn.trans hlen) (fun i hi =>
            SubtypeMTFHeight.cut hD (g i hi) (h i (by omega))
              (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi)) focus)
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | fnPtr he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hsub hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hsub hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .fnPtr rfl he₁ h
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr he₀ he h' =>
          cases he
          subst he₀
          exact .fnPtr rfl he₁ (LLBCA.SubtypeMixed.transRule h' h)
  | bot he₀ he₁ hf hc =>
      subst he₀
      exact .bot rfl he₁
        (ForgetEvidence.backward hD hw hlA h₀.erase.toSubtype hright.erase.toSubtype hf)
        (hc.trans (h₀.erase.toCompat hD hw).symm)
  | mutLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          injection he
          subst_free
          exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hd hl)
            (SubtypeMTFHeight.cut hD g h (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          injection he
          subst_free
          exact SubtypeMTFHeight.cut hD
            (g.transport (Nat.le_refl _) (MLe.kill_dead hd) AlphaRetarget.same) h hw focus
      | mutLoanSame he₀ he g =>
          injection he
          subst_free
          exact SubtypeMTFHeight.cut hD g h hw focus
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hd hl)
            (SubtypeMTFHeight.cut hD
              (g.transport (Nat.le_refl _) (MLe.refl Γ) (AlphaRetarget.same.insert_dead hd))
              h (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact SubtypeMTFHeight.cut hD
            (g.transport (Nat.le_refl _) (MLe.refl Γ) (AlphaRetarget.same.insert_dead hd))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoanRight he₀ he₁ h hf =>
      subst he₀
      exact .mutLoanRight rfl he₁
        (SubtypeMTFHeight.cut hD
          (h₀.transport (Nat.le_refl _) (MLe.kill_self Γ _) AlphaRetarget.same)
          h hw focus)
        (ForgetEvidence.backward hD hw hlA h₀.erase.toSubtype hright.erase.toSubtype hf)
  | mutLoanSame he₀ he₁ h =>
      subst he₀
      exact .mutLoanSame rfl he₁ (SubtypeMTFHeight.cut hD h₀ h hw focus)
  | shrLoanRight he₀ he₁ h =>
      subst he₀
      exact .shrLoanRight rfl he₁
        (SubtypeMTFHeight.cut hD
          (h₀.transport (Nat.le_refl _) (MLe.refl Γ) (AlphaRetarget.same.insert_right _))
          h hw focus)
  | adt he₀ he₁ hd hnα hl hnτ hτ hbc =>
      by_cases hε : ε = .circ
      case neg =>
        subst he₀ he₁
        exact .adtVia hε h₀.erase hd hnα hl hnτ (fun j hj => (hτ j hj).erase)
          (fun j hj hg => hbc j hj hε hg) (.refl rfl)
      subst hε
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀; subst he₁
      cases focus with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at small
          have hc := SubtypeMixedTFP.adt_comp_of_smaller hD small (by omega)
            hd hmid hnα hl hnτ hτ
          exact hc.2.1 Variance.le_refl (MLe.refl Γ) (by lcv_close) (by lcv_close) h₀.erase
      | true =>
          simp only [↓reduceIte] at small
          have hargs := (Value.WellFormedL.adt_iff.mp hmid).2
          cases h₀ with
          | adtVia hne => exact absurd rfl hne
          | symbolicLeft he g =>
              subst he
              exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) true)
          | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
          | ifThenElse _ he => cases he
          | resLoan _ he _ _ _ _ _ => cases he
          | resBorrow _ he _ _ _ _ => cases he
          | resLoanRight he _ _ _ _ => cases he
          | resBorrowRight he _ => cases he
          | fnPtr _ he _ => cases he
          | resLoanLeft he hpc hcf hs hce hf g =>
              subst he
              exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
                (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) true)
          | resBorrowLeft he hd g =>
              subst he
              have hr := Value.WellFormedL.resBorrow_iff.mp hw
              exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
                (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) true)
          | refl he => subst he; exact hright.erase
          | mutBorrow _ he _ _ _ => cases he
          | shrBorrow _ he _ _ => cases he
          | mutLoan _ he _ _ => cases he
          | shrLoan _ he _ _ => cases he
          | shrLoanSubsumed he₀ he hm hl' g =>
              subst he₀; subst he
              exact .shrLoanSubsumed rfl rfl hm hl'
                (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) true)
          | box _ he _ => cases he
          | tuple _ he _ _ => cases he
          | bot _ he _ _ => cases he
          | mutLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .mutLoanDeadLeft rfl rfl hd'
                (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) true)
          | shrLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .shrLoanDeadLeft rfl rfl hd'
                (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) true)
          | mutLoanRight _ he _ _ => cases he
          | mutLoanSame _ he _ => cases he
          | shrLoanRight _ he _ => cases he
          | adt he₀ he hd' hnα' hl' hnσ g =>
              injection he
              subst_free
              have hc := SubtypeMixedTFP.adt_comp_of_smaller hD small (by omega)
                hd' hw hnα' hl' hnσ g
              exact hc.1 Variance.le_refl (MLe.refl Γ) (by lcv_close) (by lcv_close) hright.erase
          | cons _ he _ _ _ _ => cases he
          | consAdt he₀ he hd' hnα' hnσ hc hi hf hnυ g =>
              injection he
              subst_free
              obtain rfl := hd'.unique hd
              refine .consAdt rfl rfl hd (by omega) (hnσ.trans hnτ) ?_ hi rfl ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) (by lcv_close) (by lcv_close)
                  (SubtypeMixedTFP.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) _ k (by omega))
          | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
          | adtStructAdt he₀ he hd' hone hnα₀ hnα₁ hnσ hc g =>
              injection he
              subst_free
              obtain rfl := hd'.unique hd
              refine .adtStructAdt rfl rfl hd hone hnα₀ (by omega) (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) (by lcv_close) (by lcv_close)
                  (SubtypeMixedTFP.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) 0 k (by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
  | cons he₀ he₁ hnτ hc hnυ hυ =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeMTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd hnα hone hnσ hg htf hnᵥ g =>
        cases he
        subst he₀; subst htf
        exact .adtStruct rfl he₁ hd hnα hone (hnσ.trans hnτ)
          (fun j hj => (hg j hj).trans (hc j (by omega))) rfl (hnᵥ.trans hnυ)
          (fun k hk => SubtypeMTFHeight.cut hD (g k hk) (hυ k (by omega))
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ hυ =>
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .consAdt rfl he₁ hd hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hi hf (hnᵥ.trans hnυ)
            (fun k hk => SubtypeMTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd' hnα' hone hnσ hg htf hnᵥ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀; subst htf; subst hf
          exact .adtStructAdt rfl he₁ hd hone hnα' hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega)))
            (fun k hk => SubtypeMTFHeight.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ hυ =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀; subst hf
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα' hl hnσ g hbc =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          by_cases hε : ε = .circ
          case neg =>
            exact .adtVia hε (.refl rfl) hd hnα' hl hnσ (fun j hj => (g j hj).erase)
              (fun j hj hg => hbc j hj hε hg) hright.erase
          subst hε
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeMixedTFP.adt_comp_of_smaller hD small (by omega)
                hd hw hnα' hl hnσ g).1 Variance.le_refl (MLe.refl Γ)
                  (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStruct rfl rfl hd (by omega) hone (hnσ.trans hnτ) ?_ rfl ?_ ?_
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedL_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedL hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SubtypeMixedTFP.adt_fields hD hd hw hnα' hl hnσ
                    (fun j hj => (g j hj).erase) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα' hnσ hg hi htf hnᵥ g =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          exact .cons rfl rfl (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeMTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          refine .adtStruct rfl rfl hd hnα₀ hone (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SubtypeMTFHeight.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus
  | adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc hυ =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀
      cases h₀ with
      | adtVia hne y hd hlenα hα hlenτ hτ hbc z =>
          have hm : SubtypeMixedTFP D Δ G ε _ _ _ _ := .adtVia hne y.erase hd hlenα hα hlenτ
            (fun j hj => (hτ j hj).erase) hbc (.refl rfl)
          exact .adtVia hne y.erase hd hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hbc
            (SubtypeMTFHeight.cut hD z hright ((hm.wellFormedL_iff hD).mp hw) focus
              ((hm.closed_iff hD).mp hlA) hlC)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeMTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeMTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeMTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα₀ hl hnσ g hbc =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          by_cases hε : ε = .circ
          case neg =>
            exact .adtVia hε (.refl rfl) hd hnα₀ hl hnσ (fun j hj => (g j hj).erase)
              (fun j hj hg => hbc j hj hε hg) hright.erase
          subst hε
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeMixedTFP.adt_comp_of_smaller hD small (by omega)
                hd hw hnα₀ hl hnσ g).1 Variance.le_refl (MLe.refl Γ)
                  (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStructAdt rfl rfl hd hone (by omega) hnα' (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedL_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedL hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SubtypeMixedTFP.adt_fields hD hd hw hnα₀ hl hnσ
                    (fun j hj => (g j hj).erase) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα₀ hnσ hg hi htf hnυ g =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          refine .consAdt rfl rfl hd hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (by omega) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SubtypeMTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
        injection he
        subst_free
        obtain rfl := hd'.unique hd
        exact .adtStructAdt rfl rfl hd hone hnα₀ hnα' (hnσ.trans hnτ)
          (fun j hj => (hg j hj).trans (hc j (by omega)))
          (fun k hk => SubtypeMTFHeight.cut hD (g k hk) (hυ k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus)
termination_by (if focus then n else m, if focus then m else n)
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf
    first
    | exact Prod.Lex.left _ _ hk
    | cases focus
      · simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
          first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega
      · simp only [Bool.true_eq_false, ↓reduceIte] at *
        first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega

/-- Cut elimination for the enriched trans-free judgement. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.trans {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value} (hD : D.WellFormed) (hw₀ : v₀.WellFormedL D Δ.toBC)
    (hl₀ : v₀.Closed) (hl₂ : v₂.Closed)
    (h₀ : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) (h₁ : SubtypeMixedTFP D Δ G ε Γ Α v₁ v₂) :
    SubtypeMixedTFP D Δ G ε Γ Α v₀ v₂ := by
  obtain ⟨n, h₀⟩ := h₀.hasHeight
  obtain ⟨m, h₁⟩ := h₁.hasHeight
  exact SubtypeMTFHeight.cut hD h₀ h₁ hw₀ true hl₀ hl₂

/-- A BC subtyping between two function pointers holds at any enclosing shared-loan set:
    it is either an equality or an instance of `Subtype-FnPtr`, whose premises ignore it. -/
theorem Subtype.fnPtr_reindex {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Subtype D Δ Γ Α' (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') := by
  rcases h.fnPtr_open_at with heq | ⟨hn, hall⟩
  · exact .refl heq
  · subst hn
    obtain ⟨βs, hβ⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes) n
    obtain ⟨hlen, hC', hC, hsat, hargs, hres⟩ := hall βs hβ
    exact .fnPtr rfl rfl hlen hβ hC' rfl hC hsat hargs hres

/-- A trans-free comparison between two function pointers is a function-pointer leaf at `∅`
    (or reflexivity); a function pointer is never trans-free below an ADT type. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.fnPtr_leaf {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) :
    ∀ n C τs τ, v₀ = .fnPtr n C τs τ →
      (∀ n' C' τs' τ', v₁ = .fnPtr n' C' τs' τ' → SubtypeMixed D Δ Γ G ε ∅ v₀ v₁) ∧
      (∀ T αs τs₁, v₁ ≠ .adt T αs τs₁) := by
  induction h using SubtypeMixedTFP.rec (motive_2 := fun _ _ _ _ _ => True) with
  | refl he =>
      intro _ _ _ _ h0
      subst he h0
      exact ⟨fun _ _ _ _ _ => .refl rfl, fun _ _ _ h1 => (by cases h1)⟩
  | literalValue hs | symbolicElim hs | symbolicSubtype hs | ifThenElse hs | symbolicLeft hs
  | mutBorrow hs | shrBorrow hs | mutLoan hs | shrLoan hs | resLoan hs | resBorrow hs
  | resLoanLeft hs | resBorrowLeft hs | shrLoanSubsumed hs | box hs | tuple hs
  | mutLoanDeadLeft hs | shrLoanDeadLeft hs | adt hs | cons hs | consAdt hs | adtStruct hs
  | adtStructAdt hs =>
      intro _ _ _ _ h0
      cases hs.symm.trans h0
  | bot _ ho | mutLoanRight _ ho | mutLoanSame _ ho | shrLoanRight _ ho
  | resLoanRight ho | resBorrowRight ho =>
      intro _ _ _ _ _
      exact ⟨fun _ _ _ _ h1 => (by cases ho.symm.trans h1),
        fun _ _ _ h1 => (by cases ho.symm.trans h1)⟩
  | fnPtr _ he₁ hs =>
      intro _ _ _ _ _
      exact ⟨fun _ _ _ _ _ => hs, fun _ _ _ h1 => (by cases he₁.symm.trans h1)⟩
  | adtVia _ _ _ _ _ _ _ _ _ ihl =>
      intro n C τs τ h0
      exact ((ihl n C τs τ h0).2 _ _ _ rfl).elim
  | covariant _ | contravariant _ | invariant _ _ => trivial

/-- **Cut elimination for `⊢_G`**: every mixed subtyping between closed, recursively well
    formed values has a transitivity-free derivation. The induction runs on the mixed
    derivation, its motive carrying both endpoints' well-formedness and closedness; every
    rule but `SubtypeMixed-Trans` maps to its `SubtypeMixedTF` twin, and
    `SubtypeMixed-Trans` is the cut-elimination theorem `SubtypeMixedTFP.trans`. Holds at every polarity `ε`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.toTransFreeRecPol {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} (hD : D.WellFormed) {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeMixed D Δ Γ G ε Α v₀ v₁)
    (hw₀ : v₀.WellFormedL D Δ.toBC) (hc₀ : v₀.Closed) (hc₁ : v₁.Closed) :
    SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁ := by
  have hw₁ := (h.pkill.wellFormedL_iff hD hc₀).mp hw₀
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α a b _ =>
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      SubtypeMixedTFP D Δ G ε Γ Α a b)
    (motive_2 := fun Γ G ε q a b _ =>
      a.WellFormedL D Δ.toBC → b.WellFormedL D Δ.toBC → a.Closed → b.Closed →
      SubtypeMixedVTFP D Δ G ε Γ q a b)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h hw₀ hw₁ hc₀ hc₁
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intros; rename_i he₀ _ _ _ _
      exact .refl he₀
  case transRule =>
      intros; rename_i _ _ _ τ₀ τ₁ τ₂ h₀₁ _ ih₀ ih₁ hw₀ hw₂ hc₀ hc₂
      have hc₁ : τ₁.Closed := (h₀₁.pkill.closed_iff hD).mp hc₀
      have hw₁ := (h₀₁.pkill.wellFormedL_iff hD hc₀).mp hw₀
      exact SubtypeMixedTFP.trans hD hw₀ hc₀ hc₂ (ih₀ hw₀ hw₁ hc₀ hc₁) (ih₁ hw₁ hw₂ hc₁ hc₂)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case fnPtrPos =>
      intros
      rename_i hmem he₀ he₁ hlen hfresh hC' hΓ' hC hsat hargs hres _ _ _ _ _ _
      exact .fnPtr he₀ he₁ (.fnPtrPos hmem he₀ he₁ hlen hfresh hC' hΓ' hC hsat hargs hres)
  case fnPtrLink =>
      intros
      rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀ he₁
      exact .fnPtr rfl rfl (.fnPtrLink rfl rfl
        (((ih hw hw' hc hc').fnPtr_leaf _ _ _ _ rfl).1 _ _ _ _ rfl))
  case fnPtrNegKill =>
      intros
      rename_i he₀ he₁ h hpure hprot _ _ _ _
      subst he₀ he₁
      exact .fnPtr rfl rfl (.fnPtrNegKill rfl rfl h.fnPtr_reindex hpure hprot)
  case fnPtrNegLocal =>
      intros
      rename_i he₀ he₁ h _ _ _ _
      subst he₀ he₁
      exact .fnPtr rfl rfl (.fnPtrNegLocal rfl rfl h.fnPtr_reindex)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case fnPtr =>
      intros
      rename_i hε he₀ he₁ h _ _ _ _
      subst he₀ he₁
      exact .fnPtr rfl rfl (.fnPtr hε rfl rfl h.fnPtr_reindex)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ _ ih _ _ _ _
      exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp) (by simp [Value.Closed, Value.ClosedIn])
        (by simp [Value.Closed, Value.ClosedIn]))
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀; subst he₁
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 (by lcv_close) (by lcv_close))
        (ih₁ hw.2.2 hw'.2.2 (by lcv_close) (by lcv_close))
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
      exact .resLoan rfl rfl hα hβ
        (ihp hr'.2.2.1 hr.2.2.1 (by lcv_close) (by lcv_close))
        (ihc hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close))
        (ihf hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close))
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hr' := Value.WellFormedL.resBorrow_iff.mp hw'
      exact .resBorrow rfl rfl hα hβ (ihp hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close))
        (ihf hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close))
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf _ hw _ hc _
      subst he₀; subst he₁
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hguard := ForgettableMixed.guard_none_of_dead hd hf
      exact .resLoanLeft rfl hr.1 hcf (.refl rfl) (Compat.refl rfl) hguard (.refl rfl)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ _ _ _
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _
      subst he₀
      exact .resLoanRight he₁ hd hpc hcf (.refl rfl)
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _
      subst he₀
      exact .resBorrowRight he₁ (.refl rfl)
  case mutBorrow =>
      intros; rename_i he₀ he₁ hle hp _ ihp ihc hw hw' hc hc'
      subst he₀; subst he₁
      obtain ⟨_, hwp, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨_, hwp', hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hw'
      exact .mutBorrow rfl rfl hle (ihp hwp' hwp (by lcv_close) (by lcv_close))
        (ihc hwc hwc' (by lcv_close) (by lcv_close))
  case shrBorrow =>
      intros; rename_i he₀ he₁ hle hss _ _ _ _
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle hss
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (Value.WellFormedL.mutLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case shrLoan =>
      intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoan rfl rfl hle (ih (Value.WellFormedL.shrLoan_iff.mp hw)
        (Value.WellFormedL.shrLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case shrLoanSubsumed =>
      intros; rename_i he₀ he₁ hmem hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanSubsumed rfl rfl hmem hle (ih (Value.WellFormedL.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case box =>
      intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw)
        (Value.WellFormedL.box_iff.mp hw') (by lcv_close) (by lcv_close))
  case tuple =>
      intros; rename_i he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen fun i hi => ih i hi
        (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Value.WellFormedL.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case bot =>
      intros; rename_i he₀ he₁ hforget hcompat _ _ _ _ _
      subst he₀; subst he₁
      exact .bot rfl rfl (Or.inl hforget) hcompat
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Value.WellFormedL.mutLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanDeadLeft rfl rfl hdead (ih (Value.WellFormedL.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ hforget ih _ hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hw (Value.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close)) (Or.inl hforget)
  case mutLoanSame =>
      intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanSame rfl rfl (ih hw (Value.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hw (Value.WellFormedL.shrLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case adt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hα _ hbc ihτ hw hw' hc hc'
      subst he₀; subst he₁
      have hwτs := (Value.WellFormedL.adt_iff.mp hw).2
      have hwτs' := (Value.WellFormedL.adt_iff.mp hw').2
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
      exact .adt rfl rfl hd hlenα hα hlenτ (fun j hj => ihτ j hj
        (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))) hbc
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      have hwadt := hw'.toWF hc'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc'
      exact .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormedL hD hd hw' k (by omega))
        (by lcv_close)
        (TypeDecl.fieldTypes_wellFormed hD hd hwadt k (by omega)).closed
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      have hwadt := hw.toWF hc
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hcompat rfl hlenυ fun k hk => ihυ k hk
        (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
        ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (TypeDecl.fieldTypes_wellFormed hD hd hwadt k hk).closed
        (by lcv_close)
  case covariant =>
      intros; rename_i ih hw hw' hc hc'
      exact .covariant (ih hw hw' hc hc')
  case contravariant =>
      intros; rename_i ih hw hw' hc hc'
      exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
      intros; rename_i ih ih' hw hw' hc hc'
      exact .invariant (ih hw hw' hc hc') (ih' hw' hw hc' hc)

/-- `SubtypeMixed.toTransFreeRecPol` at `∘`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.toTransFreeRec {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} (hD : D.WellFormed) {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁)
    (hw₀ : v₀.WellFormedL D Δ.toBC) (hc₀ : v₀.Closed) (hc₁ : v₁.Closed) :
    SubtypeMixedTFP D Δ G .circ Γ Α v₀ v₁ :=
  h.toTransFreeRecPol hD hw₀ hc₀ hc₁

/-- `SubtypeMixed.toTransFreeRec` for a well-formed source. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.toTransFree {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} (hD : D.WellFormed) {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {Α : LftSet} {v₀ v₁ : Value} (hwf : v₀.WellFormed D Δ.toBC)
    (h : SubtypeMixed D Δ Γ G .circ Α v₀ v₁) : SubtypeMixedTFP D Δ G .circ Γ Α v₀ v₁ :=
  h.toTransFreeRec hD hwf.toL hwf.closed ((h.closed_iff hD).mp hwf.closed)

end BorrowCheck.BC

end
