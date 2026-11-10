module

public import BorrowCheck.BC.Proofs.TransFree

@[expose] public section

namespace BorrowCheck.BC

/-! # Replacing a value by `⊥` at an exact `⊥` position of the target (proof lemma)

`reports/bc3-hcs-design-v17.md` Revision 2, §R2.3 (exact-position form). Along a *structural* path
(box contents, tuple components, constructor fields, mutable-borrow currents) of both the source
and the target, where the target has `⊥ A` exactly at the end of the path, replacing the source's
node there by `⊥ τ_b` (with `Compat A (⊥ τ_b)`) keeps the subtyping. The proof passes to the
trans-free form and inverts the congruences: on a structural path no one-sided rule applies (the
target is not `⊥` above the end, and neither side is a loan). No BC rule is changed. -/

/-- `σ'` is `σ` with its node `u` at the structural path `P` replaced by `w`. -/
inductive Value.ReplaceAt : Value → PathElems → Value → Value → Value → Prop
  | nil {σ w : Value} : Value.ReplaceAt σ [] σ w w
  | box {τ τ' u w : Value} {P : PathElems} :
      Value.ReplaceAt τ P u w τ' → Value.ReplaceAt (.box τ) (.deref :: P) u w (.box τ')
  | tuple {τs : List Value} {i : Nat} {τ τ' u w : Value} {P : PathElems} :
      τs[i]? = some τ → Value.ReplaceAt τ P u w τ' →
      Value.ReplaceAt (.tuple τs) (.field i :: P) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Value} {k : Nat} {υ υ' u w : Value}
      {P : PathElems} :
      υs[k]? = some υ → Value.ReplaceAt υ P u w υ' →
      Value.ReplaceAt (.cons T n τs υs) (.field k :: P) u w (.cons T n τs (υs.set k υ'))
  | mutBorrow {α : Option LftVar} {τ_p τ_c τ'_c u w : Value} {P : PathElems} :
      Value.ReplaceAt τ_c P u w τ'_c →
      Value.ReplaceAt (.mutBorrow α τ_p τ_c) (.deref :: P) u w (.mutBorrow α τ_p τ'_c)

/-- `τ` reads `u` at the structural path `P` (every node strictly above is a box, a tuple, a
    constructor value or a mutable borrow: in particular no `⊥` above `P`). -/
inductive Value.StructAt : Value → PathElems → Value → Prop
  | nil {τ : Value} : Value.StructAt τ [] τ
  | box {τ u : Value} {P : PathElems} :
      Value.StructAt τ P u → Value.StructAt (.box τ) (.deref :: P) u
  | tuple {τs : List Value} {i : Nat} {τ u : Value} {P : PathElems} :
      τs[i]? = some τ → Value.StructAt τ P u → Value.StructAt (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Value} {k : Nat} {υ u : Value} {P : PathElems} :
      υs[k]? = some υ → Value.StructAt υ P u →
      Value.StructAt (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Value} {P : PathElems} :
      Value.StructAt τ_c P u → Value.StructAt (.mutBorrow α τ_p τ_c) (.deref :: P) u

/-- **Trans-free form.** -/
theorem SubtypeTF.replaceBot {D : DeclCtx} {Δ : TyVarCtx} {A τ_b : Value}
    (hc : Compat D A (.bot τ_b)) :
    ∀ {σ P u w σ'}, Value.ReplaceAt σ P u w σ' → w = .bot τ_b →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ : Value}, SubtypeTF D Δ Γ Α σ τ → τ.WellFormed D Δ →
        Value.StructAt τ P (.bot A) → SubtypeTF D Δ Γ Α σ' τ := by
  intro σ P u w σ' hrep hwb
  induction hrep with
  | nil =>
      intro Γ Α τ _ hwf hτ
      subst hwb
      cases hτ
      exact .bot rfl rfl (.bot rfl) hc (Value.WellFormed.bot_iff.mp hwf)
  | @box τ₀ τ₀' u w P hrep ih =>
      intro Γ Α τ h hwf hτ
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          have hwf₁ := Value.WellFormed.box_iff.mp hwf
          cases h with
          | refl he => cases he; exact .box rfl rfl (ih hwb (.refl rfl) hwf₁ hτ₁)
          | box h0 h1 hc' => cases h0; cases h1; exact .box rfl rfl (ih hwb hc' hwf₁ hτ₁)
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow => cases h <;> simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c τ'_c u w P hrep ih =>
      intro Γ Α τ h hwf hτ
      cases hτ with
      | @mutBorrow β τ'_p τ₁ _ _ hτ₁ =>
          obtain ⟨-, hwfp, hwf₁, hcl⟩ := Value.WellFormed.mutBorrow_iff.mp hwf
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
                rcases α with _ | (x | ⟨d, i⟩)
                · exact ⟨none, rfl⟩
                · exact ⟨some x, rfl⟩
                · simp [LftVar.ClosedIn] at hcl
              exact .mutBorrow rfl rfl (BC.LftLe.refl rfl) (.refl rfl)
                (ih hwb (.refl rfl) hwf₁ hτ₁) hwfp
          | mutBorrow h0 h1 hge hp hcur hw =>
              simp only [Value.mutBorrow.injEq] at h0 h1
              obtain ⟨e1, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              subst e1 e2
              exact .mutBorrow rfl rfl hge hp (ih hwb hcur hwf₁ hτ₁) hw
          | _ => simp only [reduceCtorEq] at *
      | box => cases h <;> simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ τ₀' u w P hget hrep ih =>
      intro Γ Α τ h hwf hτ
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          have hwf₁ : τ₁.WellFormed D Δ :=
            Value.WellFormed.tuple_iff.mp hwf τ₁ (List.mem_of_getElem? hget')
          have key : ∀ (hlen : τs.length = τs'.length), SubtypeTF D Δ Γ Α τ₀ τ₁ →
              (∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] (τs'[j]'(hlen ▸ hj))) →
              SubtypeTF D Δ Γ Α (.tuple (τs.set i τ₀')) (.tuple τs') := by
            intro hlen h₁ hall
            refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
            have hj' : j < τs.length := by simpa using hj
            by_cases hji : j = i
            · subst hji
              have e₁ : τs'[j]'(hlen ▸ hj') = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              simp only [List.getElem_set_self, e₁]
              exact ih hwb h₁ hwf₁ hτ₁
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact hall j hj'
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact key rfl (.refl rfl) fun j hj => .refl rfl
          | tuple h0 h1 hlen hall =>
              cases h0; cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact key hlen h₁ hall
          | _ => simp only [reduceCtorEq] at *
      | cons => cases h <;> simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ υ' u w P hget hrep ih =>
      intro Γ Α τ h hwf hτ
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          obtain ⟨hwfτs, -, hwfυs⟩ := Value.WellFormed.cons_iff.mp hwf
          have hwf₁ : υ₁.WellFormed D Δ := hwfυs υ₁ (List.mem_of_getElem? hget')
          have key : ∀ (hlenτ : τs.length = τs'.length)
              (hc' : ∀ j (hj : j < τs.length), Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
              (hlen : υs.length = υs'.length), SubtypeTF D Δ Γ Α υ υ₁ →
              (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] (υs'[j]'(hlen ▸ hj))) →
              SubtypeTF D Δ Γ Α (.cons T n τs (υs.set k υ')) (.cons T n τs' υs') := by
            intro hlenτ hc' hlen h₁ hall
            refine .cons rfl rfl hlenτ hc' (by simpa using hlen) (fun j hj => ?_)
              (fun j hj => hwfτs _ (List.getElem_mem hj))
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              have e₁ : υs'[j]'(hlen ▸ hj') = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              simp only [List.getElem_set_self, e₁]
              exact ih hwb h₁ hwf₁ hτ₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact key rfl (fun _ _ => .refl rfl) rfl (.refl rfl) fun j hj => .refl rfl
          | cons h0 h1 hlenτ hc' hlen hall hw =>
              cases h0; cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact key hlenτ hc' hlen h₁ hall
          | _ => simp only [reduceCtorEq] at *
      | tuple => cases h <;> simp only [reduceCtorEq] at *

/-- **Replacing a node by a subtype of it** along a structural path gives a subtype of the
    original (the congruences, siblings Refl). -/
theorem SubtypeTF.replaceAt_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P u w σ'}, Value.ReplaceAt σ P u w σ' → σ.WellFormed D Δ →
      (∀ Α, SubtypeTF D Δ Γ Α w u) → ∀ {Α : LftSet}, SubtypeTF D Δ Γ Α σ' σ := by
  intro σ P u w σ' hrep
  induction hrep with
  | nil => exact fun _ hleaf Α => hleaf Α
  | box hrep ih =>
      exact fun hwf hleaf Α => .box rfl rfl (ih (Value.WellFormed.box_iff.mp hwf) hleaf)
  | @mutBorrow α τ_p τ_c τ'_c u w P hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, hwfp, hwf₁, hcl⟩ := Value.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
        rcases α with _ | (x | ⟨d, i⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some x, rfl⟩
        · simp [LftVar.ClosedIn] at hcl
      exact .mutBorrow rfl rfl (BC.LftLe.refl rfl) (.refl rfl) (ih hwf₁ hleaf) hwfp
  | @tuple τs i τ₀ τ₀' u w P hget hrep ih =>
      intro hwf hleaf Α
      have hwf₀ : τ₀.WellFormed D Δ :=
        Value.WellFormed.tuple_iff.mp hwf τ₀ (List.mem_of_getElem? hget)
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        have e₀ : τs[j] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
        simp only [List.getElem_set_self, e₀]
        exact ih hwf₀ hleaf
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact .refl rfl
  | @cons T n τs υs k υ υ' u w P hget hrep ih =>
      intro hwf hleaf Α
      obtain ⟨hwfτs, -, hwfυs⟩ := Value.WellFormed.cons_iff.mp hwf
      have hwf₀ : υ.WellFormed D Δ := hwfυs υ (List.mem_of_getElem? hget)
      refine .cons rfl rfl rfl (fun _ _ => Compat.refl rfl) (by simp) (fun j hj => ?_)
        (fun j hj => hwfτs _ (List.getElem_mem hj))
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        have e₀ : υs[j] = υ := (List.getElem?_eq_some_iff.mp hget).2
        simp only [List.getElem_set_self, e₀]
        exact ih hwf₀ hleaf
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact .refl rfl

/-- NORM's leaf at a dead view: `&∅ mut (τ_p | τ_c) ≤ &α mut (τ_p | τ_c)` when `α` is dead. -/
theorem SubtypeTF.mutBorrow_none_le_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option Lifetime} {τ_p τ_c : Value} (hd : LftDead Γ α)
    (hwf : τ_p.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow α τ_p τ_c) :=
  .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl) hwf

/-- `σ'` is `σ` with a node `u` replaced by `w` along a path through the congruence positions of
    the BC view (`reports/bc3-hcs-design-v17.md` R9.2 (ii)): the structural positions of
    `Value.ReplaceAt`, plus loan contents (mutable, shared, reserved) and conditional branches;
    `keep` is a change invisible to the BC view (inside an activated reserved borrow or loan). -/
inductive Value.ReplaceIn : Value → Value → Value → Value → Prop
  | nil {σ w : Value} : Value.ReplaceIn σ σ w w
  | keep {σ u w : Value} : Value.ReplaceIn σ u w σ
  | box {τ τ' u w : Value} : Value.ReplaceIn τ u w τ' → Value.ReplaceIn (.box τ) u w (.box τ')
  | tuple {τs : List Value} {i : Nat} {τ τ' u w : Value} :
      τs[i]? = some τ → Value.ReplaceIn τ u w τ' →
      Value.ReplaceIn (.tuple τs) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Value} {k : Nat} {υ υ' u w : Value} :
      υs[k]? = some υ → Value.ReplaceIn υ u w υ' →
      Value.ReplaceIn (.cons T n τs υs) u w (.cons T n τs (υs.set k υ'))
  | mutBorrow {α : Option LftVar} {τ_p τ_c τ'_c u w : Value} :
      Value.ReplaceIn τ_c u w τ'_c →
      Value.ReplaceIn (.mutBorrow α τ_p τ_c) u w (.mutBorrow α τ_p τ'_c)
  | mutLoan {α : Option LftVar} {τ τ' u w : Value} :
      Value.ReplaceIn τ u w τ' → Value.ReplaceIn (.mutLoan α τ) u w (.mutLoan α τ')
  | shrLoan {α : Option LftVar} {τ τ' u w : Value} :
      Value.ReplaceIn τ u w τ' → Value.ReplaceIn (.shrLoan α τ) u w (.shrLoan α τ')
  | resLoan {α β : Option LftVar} {τ_p τ_c τ'_c τ_f u w : Value} :
      Value.ReplaceIn τ_c u w τ'_c →
      Value.ReplaceIn (.resLoan α τ_p τ_c β τ_f) u w (.resLoan α τ_p τ'_c β τ_f)
  | iteLeft {s : SymbolId} {τ₀ τ'₀ τ₁ u w : Value} :
      Value.ReplaceIn τ₀ u w τ'₀ →
      Value.ReplaceIn (.ifThenElse s τ₀ τ₁) u w (.ifThenElse s τ'₀ τ₁)
  | iteRight {s : SymbolId} {τ₀ τ₁ τ'₁ u w : Value} :
      Value.ReplaceIn τ₁ u w τ'₁ →
      Value.ReplaceIn (.ifThenElse s τ₀ τ₁) u w (.ifThenElse s τ₀ τ'₁)

/-- A structural replacement is a replacement along congruence positions. -/
theorem Value.ReplaceAt.replaceIn {σ u w σ' : Value} {P : PathElems}
    (h : Value.ReplaceAt σ P u w σ') : Value.ReplaceIn σ u w σ' := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih

private theorem LftVar.closed_lifetime {α : Option LftVar} (h : LftVar.ClosedIn [] α) :
    ∃ a : Option Lifetime, (a : Option LftVar) = α := by
  rcases α with _ | (x | ⟨d, i⟩)
  · exact ⟨none, rfl⟩
  · exact ⟨some x, rfl⟩
  · simp [LftVar.ClosedIn] at h

/-- **Replacing a node by a subtype of it** along congruence positions (`Value.ReplaceIn`) gives
    a subtype of the original (the congruences at every index, siblings Refl). -/
theorem SubtypeTF.replaceIn_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ u w σ'}, Value.ReplaceIn σ u w σ' → σ.WellFormed D Δ →
      (∀ Α, SubtypeTF D Δ Γ Α w u) → ∀ {Α : LftSet}, SubtypeTF D Δ Γ Α σ' σ := by
  intro σ u w σ' hrep
  induction hrep with
  | nil => exact fun _ hleaf Α => hleaf Α
  | keep => exact fun _ _ _ => .refl rfl
  | box hrep ih =>
      exact fun hwf hleaf Α => .box rfl rfl (ih (Value.WellFormed.box_iff.mp hwf) hleaf)
  | @mutBorrow α τ_p τ_c τ'_c u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, hwfp, hwf₁, hcl⟩ := Value.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcl
      exact .mutBorrow rfl rfl (BC.LftLe.refl rfl) (.refl rfl) (ih hwf₁ hleaf) hwfp
  | @mutLoan α τ τ' u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨hwf₁, hcl⟩ := Value.WellFormed.mutLoan_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcl
      exact .mutLoan rfl rfl (BC.LftLe.refl rfl) (ih hwf₁ hleaf)
  | @shrLoan α τ τ' u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨hwf₁, hcl⟩ := Value.WellFormed.shrLoan_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcl
      exact .shrLoan rfl rfl (BC.LftLe.refl rfl) (ih hwf₁ hleaf)
  | @resLoan α β τ_p τ_c τ'_c τ_f u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, -, hwfp, hwfc, -, hcla, hclb⟩ := Value.WellFormed.resLoan_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcla
      obtain ⟨b, rfl⟩ := LftVar.closed_lifetime hclb
      exact .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (.refl rfl)
        (ih hwfc hleaf) (.refl rfl) hwfp
  | iteLeft hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, hwf₀, -⟩ := Value.WellFormed.ifThenElse_iff.mp hwf
      exact .ifThenElse rfl rfl (ih hwf₀ hleaf) (.refl rfl)
  | iteRight hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, -, hwf₁⟩ := Value.WellFormed.ifThenElse_iff.mp hwf
      exact .ifThenElse rfl rfl (.refl rfl) (ih hwf₁ hleaf)
  | @tuple τs i τ₀ τ₀' u w hget hrep ih =>
      intro hwf hleaf Α
      have hwf₀ : τ₀.WellFormed D Δ :=
        Value.WellFormed.tuple_iff.mp hwf τ₀ (List.mem_of_getElem? hget)
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        have e₀ : τs[j] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
        simp only [List.getElem_set_self, e₀]
        exact ih hwf₀ hleaf
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact .refl rfl
  | @cons T n τs υs k υ υ' u w hget hrep ih =>
      intro hwf hleaf Α
      obtain ⟨hwfτs, -, hwfυs⟩ := Value.WellFormed.cons_iff.mp hwf
      have hwf₀ : υ.WellFormed D Δ := hwfυs υ (List.mem_of_getElem? hget)
      refine .cons rfl rfl rfl (fun _ _ => Compat.refl rfl) (by simp) (fun j hj => ?_)
        (fun j hj => hwfτs _ (List.getElem_mem hj))
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        have e₀ : υs[j] = υ := (List.getElem?_eq_some_iff.mp hget).2
        simp only [List.getElem_set_self, e₀]
        exact ih hwf₀ hleaf
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact .refl rfl

/-- **`BC.Subtype.replace_botAt`** (exact-position form, v17.2 §R2.3): replacing the source's node at
    a structural path where the target has `⊥ A` by `⊥ τ_b`, with `Compat A (⊥ τ_b)`, keeps the
    subtyping. -/
theorem Subtype.replace_botAt {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' u A τ_b : Value} {P : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hrep : Value.ReplaceAt σ P u (.bot τ_b) σ') (hτ : Value.StructAt τ P (.bot A))
    (hc : Compat D A (.bot τ_b)) : Subtype D Δ Γ Α σ' τ :=
  ((h.toTransFree hD hwfσ).replaceBot hc hrep rfl hwfτ hτ).toSubtype

end BorrowCheck.BC

end
