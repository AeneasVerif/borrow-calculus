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
inductive Ty.ReplaceAt : Ty → PathElems → Ty → Ty → Ty → Prop
  | nil {σ w : Ty} : Ty.ReplaceAt σ [] σ w w
  | box {τ τ' u w : Ty} {P : PathElems} :
      Ty.ReplaceAt τ P u w τ' → Ty.ReplaceAt (.box τ) (.deref :: P) u w (.box τ')
  | tuple {τs : List Ty} {i : Nat} {τ τ' u w : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.ReplaceAt τ P u w τ' →
      Ty.ReplaceAt (.tuple τs) (.field i :: P) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ υ' u w : Ty}
      {P : PathElems} :
      υs[k]? = some υ → Ty.ReplaceAt υ P u w υ' →
      Ty.ReplaceAt (.cons T n τs υs) (.field k :: P) u w (.cons T n τs (υs.set k υ'))
  | mutBorrow {α : Option LftVar} {τ_p τ_c τ'_c u w : Ty} {P : PathElems} :
      Ty.ReplaceAt τ_c P u w τ'_c →
      Ty.ReplaceAt (.mutBorrow α τ_p τ_c) (.deref :: P) u w (.mutBorrow α τ_p τ'_c)

/-- The replacement at a structural path is determined by the source, the path and the new node. -/
theorem Ty.ReplaceAt.det {σ σ₁ σ₂ u u' w : Ty} {P : PathElems} (h₁ : Ty.ReplaceAt σ P u w σ₁)
    (h₂ : Ty.ReplaceAt σ P u' w σ₂) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ u' with
  | nil =>
      cases h₂
      rfl
  | box _ ih =>
      cases h₂ with
      | box h => rw [ih h]
  | tuple hget _ ih =>
      cases h₂ with
      | tuple hget' h =>
          rw [hget] at hget'
          cases hget'
          rw [ih h]
  | cons hget _ ih =>
      cases h₂ with
      | cons hget' h =>
          rw [hget] at hget'
          cases hget'
          rw [ih h]
  | mutBorrow _ ih =>
      cases h₂ with
      | mutBorrow h => rw [ih h]

/-- `τ` reads `u` at the structural path `P` (every node strictly above is a box, a tuple, a
    constructor value or a mutable borrow: in particular no `⊥` above `P`). -/
inductive Ty.StructAt : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.StructAt τ [] τ
  | box {τ u : Ty} {P : PathElems} :
      Ty.StructAt τ P u → Ty.StructAt (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.StructAt τ P u → Ty.StructAt (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.StructAt υ P u →
      Ty.StructAt (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.StructAt τ_c P u → Ty.StructAt (.mutBorrow α τ_p τ_c) (.deref :: P) u

/-- No mutable borrow crossed by the structural path `P` of `τ` has a dead lifetime in `Γ`
    (proof-only). Subtype-MutableBorrow-Dead-Right relates any forgettable source to a dead
    mutable borrow without comparing their contents, so replacing a node of the source below
    a dead borrow of the target by `⊥` does not keep the subtyping. -/
def Ty.PathLive (Γ : LftCtx) : Ty → PathElems → Prop
  | .box τ, .deref :: P => Ty.PathLive Γ τ P
  | .mutBorrow α _ τ_c, .deref :: P =>
      (∀ a : Option Lifetime, (a : Option LftVar) = α → ¬ LftDead Γ a) ∧ Ty.PathLive Γ τ_c P
  | .tuple τs, .field i :: P => ∀ τ ∈ τs[i]?, Ty.PathLive Γ τ P
  | .cons _ _ _ υs, .field k :: P => ∀ υ ∈ υs[k]?, Ty.PathLive Γ υ P
  | _, _ => True

/-- **Trans-free form.** -/
theorem SubtypeTF.replaceBot {D : DeclCtx} {Δ : TyVarCtx} {A τ_b : Ty}
    (hc : Compat D A (.bot τ_b)) :
    ∀ {σ P u w σ'}, Ty.ReplaceAt σ P u w σ' → w = .bot τ_b →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ : Ty}, SubtypeTF D Δ Γ Α σ τ → τ.WellFormed D Δ →
        Ty.StructAt τ P (.bot A) → Ty.PathLive Γ τ P → SubtypeTF D Δ Γ Α σ' τ := by
  intro σ P u w σ' hrep hwb
  induction hrep with
  | nil =>
      intro Γ Α τ _ hwf hτ _
      subst hwb
      cases hτ
      exact .bot rfl rfl (.bot rfl) hc (Ty.WellFormed.bot_iff.mp hwf)
  | @box τ₀ τ₀' u w P hrep ih =>
      intro Γ Α τ h hwf hτ hl
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          have hwf₁ := Ty.WellFormed.box_iff.mp hwf
          have hl₁ : Ty.PathLive Γ τ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl
          cases h with
          | refl he => cases he; exact .box rfl rfl (ih hwb (.refl rfl) hwf₁ hτ₁ hl₁)
          | box h0 h1 hc' => cases h0; cases h1; exact .box rfl rfl (ih hwb hc' hwf₁ hτ₁ hl₁)
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c τ'_c u w P hrep ih =>
      intro Γ Α τ h hwf hτ hl
      cases hτ with
      | @mutBorrow β τ'_p τ₁ _ _ hτ₁ =>
          obtain ⟨-, hwfp, hwf₁, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
          simp only [Ty.PathLive] at hl
          obtain ⟨hβ, hl₁⟩ := hl
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
                rcases α with _ | (x | ⟨d, i⟩)
                · exact ⟨none, rfl⟩
                · exact ⟨some x, rfl⟩
                · simp [LftVar.ClosedIn] at hcl
              exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl)
                (ih hwb (.refl rfl) hwf₁ hτ₁ hl₁) hwfp
          | mutBorrow h0 h1 hge hp hcur hw =>
              simp only [Ty.mutBorrow.injEq] at h0 h1
              obtain ⟨e1, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              subst e1 e2
              exact .mutBorrow rfl rfl hge hp (ih hwb hcur hwf₁ hτ₁ hl₁) hw
          | mutBorrowDeadRight h1 hd _ _ _ =>
              simp only [Ty.mutBorrow.injEq] at h1
              exact absurd hd (hβ _ h1.1.symm)
          | _ => simp only [reduceCtorEq] at *
      | box => cases h <;> simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ τ₀' u w P hget hrep ih =>
      intro Γ Α τ h hwf hτ hl
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          have hl₁ : Ty.PathLive Γ τ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl τ₁ (by simp [hget'])
          have hwf₁ : τ₁.WellFormed D Δ :=
            Ty.WellFormed.tuple_iff.mp hwf τ₁ (List.mem_of_getElem? hget')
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
              exact ih hwb h₁ hwf₁ hτ₁ hl₁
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
      intro Γ Α τ h hwf hτ hl
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          have hl₁ : Ty.PathLive Γ υ₁ P := by
            simp only [Ty.PathLive] at hl
            exact hl υ₁ (by simp [hget'])
          obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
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
              exact ih hwb h₁ hwf₁ hτ₁ hl₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact key rfl (fun _ _ => .reflOld rfl) rfl (.refl rfl) fun j hj => .refl rfl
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

/-- **Trans-free form, dead borrows of the target allowed.** Where the path crosses a mutable
    borrow of the target that is dead in `Γ` (Subtype-MutableBorrow-Dead-Right), the source node
    `s` there must stay forgettable, and compatible with itself, once replaced (`hdr`). -/
theorem SubtypeTF.replaceBotOf {D : DeclCtx} {Δ : TyVarCtx} {A τ_b : Ty}
    (hc : Compat D A (.bot τ_b)) :
    ∀ {σ P u w σ'}, Ty.ReplaceAt σ P u w σ' → w = .bot τ_b →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ : Ty}, SubtypeTF D Δ Γ Α σ τ → τ.WellFormed D Δ →
        Ty.StructAt τ P (.bot A) →
        (∀ (Q₁ Q₂ : PathElems) (s s' : Ty) (Α' : LftSet) (β : Option Lifetime) (τp τc : Ty),
          P = Q₁ ++ .deref :: Q₂ → Ty.StructAt σ Q₁ s → Ty.ReplaceAt s (.deref :: Q₂) u w s' →
          Ty.StructAt τ Q₁ (.mutBorrow β τp τc) → LftDead Γ β →
          Forgettable D Δ Γ Α' false s → Forgettable D Δ Γ Α' false s' ∧ Compat D s' s) →
        SubtypeTF D Δ Γ Α σ' τ := by
  intro σ P u w σ' hrep hwb
  induction hrep with
  | nil =>
      intro Γ Α τ _ hwf hτ _
      subst hwb
      cases hτ
      exact .bot rfl rfl (.bot rfl) hc (Ty.WellFormed.bot_iff.mp hwf)
  | @box τ₀ τ₀' u w P hrep ih =>
      intro Γ Α τ h hwf hτ hdr
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          have hwf₁ := Ty.WellFormed.box_iff.mp hwf
          have hdr₁ : ∀ (Q₁ Q₂ : PathElems) (s s' : Ty) (Α' : LftSet) (β : Option Lifetime)
              (τp τc : Ty), P = Q₁ ++ .deref :: Q₂ → Ty.StructAt τ₀ Q₁ s →
              Ty.ReplaceAt s (.deref :: Q₂) u w s' → Ty.StructAt τ₁ Q₁ (.mutBorrow β τp τc) →
              LftDead Γ β → Forgettable D Δ Γ Α' false s →
              Forgettable D Δ Γ Α' false s' ∧ Compat D s' s :=
            fun Q₁ Q₂ s s' Α' β τp τc hP hs hr ht hd =>
              hdr (.deref :: Q₁) Q₂ s s' Α' β τp τc (by rw [hP]; rfl) (.box hs) hr (.box ht) hd
          cases h with
          | refl he => cases he; exact .box rfl rfl (ih hwb (.refl rfl) hwf₁ hτ₁ hdr₁)
          | box h0 h1 hc' => cases h0; cases h1; exact .box rfl rfl (ih hwb hc' hwf₁ hτ₁ hdr₁)
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c τ'_c u w P hrep ih =>
      intro Γ Α τ h hwf hτ hdr
      cases hτ with
      | @mutBorrow β τ'_p τ₁ _ _ hτ₁ =>
          obtain ⟨-, hwfp, hwf₁, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
          have hdr₁ : ∀ (Q₁ Q₂ : PathElems) (s s' : Ty) (Α' : LftSet) (β' : Option Lifetime)
              (τp τc : Ty), P = Q₁ ++ .deref :: Q₂ → Ty.StructAt τ_c Q₁ s →
              Ty.ReplaceAt s (.deref :: Q₂) u w s' → Ty.StructAt τ₁ Q₁ (.mutBorrow β' τp τc) →
              LftDead Γ β' → Forgettable D Δ Γ Α' false s →
              Forgettable D Δ Γ Α' false s' ∧ Compat D s' s :=
            fun Q₁ Q₂ s s' Α' β' τp τc hP hs hr ht hd =>
              hdr (.deref :: Q₁) Q₂ s s' Α' β' τp τc (by rw [hP]; rfl) (.mutBorrow hs) hr
                (.mutBorrow ht) hd
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
                rcases α with _ | (x | ⟨d, i⟩)
                · exact ⟨none, rfl⟩
                · exact ⟨some x, rfl⟩
                · simp [LftVar.ClosedIn] at hcl
              exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl)
                (ih hwb (.refl rfl) hwf₁ hτ₁ hdr₁) hwfp
          | mutBorrow h0 h1 hge hp hcur hw =>
              simp only [Ty.mutBorrow.injEq] at h0 h1
              obtain ⟨e1, rfl, rfl⟩ := h0
              obtain ⟨e2, rfl, rfl⟩ := h1
              subst e1 e2
              exact .mutBorrow rfl rfl hge hp (ih hwb hcur hwf₁ hτ₁ hdr₁) hw
          | @mutBorrowDeadRight _ _ _ _ a τp τc h1 hd hf hpc hc' =>
              have ht : Ty.StructAt (.mutBorrow β τ'_p τ₁) [] (.mutBorrow a τp τc) := by
                rw [h1]
                exact .nil
              obtain ⟨hf', hcs⟩ := hdr [] P _ _ Α a τp τc rfl .nil (.mutBorrow hrep) ht hd hf
              exact .mutBorrowDeadRight h1 hd hf' hpc (.trans hcs hc')
          | _ => simp only [reduceCtorEq] at *
      | box =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ τ₀' u w P hget hrep ih =>
      intro Γ Α τ h hwf hτ hdr
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          have hdr₁ : ∀ (Q₁ Q₂ : PathElems) (s s' : Ty) (Α' : LftSet) (β : Option Lifetime)
              (τp τc : Ty), P = Q₁ ++ .deref :: Q₂ → Ty.StructAt τ₀ Q₁ s →
              Ty.ReplaceAt s (.deref :: Q₂) u w s' → Ty.StructAt τ₁ Q₁ (.mutBorrow β τp τc) →
              LftDead Γ β → Forgettable D Δ Γ Α' false s →
              Forgettable D Δ Γ Α' false s' ∧ Compat D s' s :=
            fun Q₁ Q₂ s s' Α' β τp τc hP hs hr ht hd =>
              hdr (.field i :: Q₁) Q₂ s s' Α' β τp τc (by rw [hP]; rfl) (.tuple hget hs) hr
                (.tuple hget' ht) hd
          have hwf₁ : τ₁.WellFormed D Δ :=
            Ty.WellFormed.tuple_iff.mp hwf τ₁ (List.mem_of_getElem? hget')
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
              exact ih hwb h₁ hwf₁ hτ₁ hdr₁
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
      | cons =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ υ' u w P hget hrep ih =>
      intro Γ Α τ h hwf hτ hdr
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          have hdr₁ : ∀ (Q₁ Q₂ : PathElems) (s s' : Ty) (Α' : LftSet) (β : Option Lifetime)
              (τp τc : Ty), P = Q₁ ++ .deref :: Q₂ → Ty.StructAt υ Q₁ s →
              Ty.ReplaceAt s (.deref :: Q₂) u w s' → Ty.StructAt υ₁ Q₁ (.mutBorrow β τp τc) →
              LftDead Γ β → Forgettable D Δ Γ Α' false s →
              Forgettable D Δ Γ Α' false s' ∧ Compat D s' s :=
            fun Q₁ Q₂ s s' Α' β τp τc hP hs hr ht hd =>
              hdr (.field k :: Q₁) Q₂ s s' Α' β τp τc (by rw [hP]; rfl) (.cons hget hs) hr
                (.cons hget' ht) hd
          obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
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
              exact ih hwb h₁ hwf₁ hτ₁ hdr₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'; cases hget'
              exact key rfl (fun _ _ => .reflOld rfl) rfl (.refl rfl) fun j hj => .refl rfl
          | cons h0 h1 hlenτ hc' hlen hall hw =>
              cases h0; cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact key hlenτ hc' hlen h₁ hall
          | _ => simp only [reduceCtorEq] at *
      | tuple =>
          cases h with
          | _ => simp only [reduceCtorEq] at *

/-- **`BC.Subtype.replace_botAtOf`**: `BC.Subtype.replace_botAt` with the dead mutable borrows of
    the target crossed by the path allowed, given that the source node below each of them stays
    forgettable and compatible once replaced (`hdr`). -/
theorem Subtype.replace_botAtOf {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' u A τ_b : Ty} {P : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hrep : Ty.ReplaceAt σ P u (.bot τ_b) σ') (hτ : Ty.StructAt τ P (.bot A))
    (hc : Compat D A (.bot τ_b))
    (hdr : ∀ (Q₁ Q₂ : PathElems) (s s' : Ty) (Α' : LftSet) (β : Option Lifetime) (τp τc : Ty),
      P = Q₁ ++ .deref :: Q₂ → Ty.StructAt σ Q₁ s → Ty.ReplaceAt s (.deref :: Q₂) u (.bot τ_b) s' →
      Ty.StructAt τ Q₁ (.mutBorrow β τp τc) → LftDead Γ β →
      Forgettable D Δ Γ Α' false s → Forgettable D Δ Γ Α' false s' ∧ Compat D s' s) :
    Subtype D Δ Γ Α σ' τ :=
  ((h.toTransFree hD hwfσ).replaceBotOf hc hrep rfl hwfτ hτ hdr).toSubtype


/-- **Replacing a node by a subtype of it** along a structural path gives a subtype of the
    original (the congruences, siblings Refl). -/
theorem SubtypeTF.replaceAt_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P u w σ'}, Ty.ReplaceAt σ P u w σ' → σ.WellFormed D Δ →
      (∀ Α, SubtypeTF D Δ Γ Α w u) → ∀ {Α : LftSet}, SubtypeTF D Δ Γ Α σ' σ := by
  intro σ P u w σ' hrep
  induction hrep with
  | nil => exact fun _ hleaf Α => hleaf Α
  | box hrep ih =>
      exact fun hwf hleaf Α => .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hwf) hleaf)
  | @mutBorrow α τ_p τ_c τ'_c u w P hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, hwfp, hwf₁, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
        rcases α with _ | (x | ⟨d, i⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some x, rfl⟩
        · simp [LftVar.ClosedIn] at hcl
      exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl) (ih hwf₁ hleaf) hwfp
  | @tuple τs i τ₀ τ₀' u w P hget hrep ih =>
      intro hwf hleaf Α
      have hwf₀ : τ₀.WellFormed D Δ :=
        Ty.WellFormed.tuple_iff.mp hwf τ₀ (List.mem_of_getElem? hget)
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
      obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hwf₀ : υ.WellFormed D Δ := hwfυs υ (List.mem_of_getElem? hget)
      refine .cons rfl rfl rfl (fun _ _ => Compat.reflOld rfl) (by simp) (fun j hj => ?_)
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
    {Α : LftSet} {α : Option Lifetime} {τ_p τ_c : Ty} (hd : LftDead Γ α)
    (hwf : τ_p.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow α τ_p τ_c) :=
  .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl) hwf

/-- `σ'` is `σ` with a node `u` replaced by `w` along a path through the congruence positions of
    the BC view (`reports/bc3-hcs-design-v17.md` R9.2 (ii)): the structural positions of
    `Value.ReplaceAt`, plus loan contents (mutable, shared, reserved) and conditional branches;
    `keep` is a change invisible to the BC view (inside an activated reserved borrow or loan). -/
inductive Ty.ReplaceIn : Ty → Ty → Ty → Ty → Prop
  | nil {σ w : Ty} : Ty.ReplaceIn σ σ w w
  | keep {σ u w : Ty} : Ty.ReplaceIn σ u w σ
  | box {τ τ' u w : Ty} : Ty.ReplaceIn τ u w τ' → Ty.ReplaceIn (.box τ) u w (.box τ')
  | tuple {τs : List Ty} {i : Nat} {τ τ' u w : Ty} :
      τs[i]? = some τ → Ty.ReplaceIn τ u w τ' →
      Ty.ReplaceIn (.tuple τs) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ υ' u w : Ty} :
      υs[k]? = some υ → Ty.ReplaceIn υ u w υ' →
      Ty.ReplaceIn (.cons T n τs υs) u w (.cons T n τs (υs.set k υ'))
  | mutBorrow {α : Option LftVar} {τ_p τ_c τ'_c u w : Ty} :
      Ty.ReplaceIn τ_c u w τ'_c →
      Ty.ReplaceIn (.mutBorrow α τ_p τ_c) u w (.mutBorrow α τ_p τ'_c)
  | mutLoan {α : Option LftVar} {τ τ' u w : Ty} :
      Ty.ReplaceIn τ u w τ' → Ty.ReplaceIn (.mutLoan α τ) u w (.mutLoan α τ')
  | shrLoan {α : Option LftVar} {τ τ' u w : Ty} :
      Ty.ReplaceIn τ u w τ' → Ty.ReplaceIn (.shrLoan α τ) u w (.shrLoan α τ')
  | resLoan {α β : Option LftVar} {τ_p τ_c τ'_c τ_f u w : Ty} :
      Ty.ReplaceIn τ_c u w τ'_c →
      Ty.ReplaceIn (.resLoan α τ_p τ_c β τ_f) u w (.resLoan α τ_p τ'_c β τ_f)
  | iteLeft {s : SymbolicId} {τ₀ τ'₀ τ₁ u w : Ty} :
      Ty.ReplaceIn τ₀ u w τ'₀ →
      Ty.ReplaceIn (.ifThenElse s τ₀ τ₁) u w (.ifThenElse s τ'₀ τ₁)
  | iteRight {s : SymbolicId} {τ₀ τ₁ τ'₁ u w : Ty} :
      Ty.ReplaceIn τ₁ u w τ'₁ →
      Ty.ReplaceIn (.ifThenElse s τ₀ τ₁) u w (.ifThenElse s τ₀ τ'₁)
  /-- (Merge with sets of variants) a field of a present variant of a set of variants. -/
  | variants {T : String} {τs : List Ty} {W : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ υ' u w : Ty} :
      Variants.lookup W n = some υs → υs[k]? = some υ → Ty.ReplaceIn υ u w υ' →
      Ty.ReplaceIn (.variants T τs W) u w (.variants T τs (W.set n (some (υs.set k υ'))))

/-- A structural replacement is a replacement along congruence positions. -/
theorem Ty.ReplaceAt.replaceIn {σ u w σ' : Ty} {P : PathElems}
    (h : Ty.ReplaceAt σ P u w σ') : Ty.ReplaceIn σ u w σ' := by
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

/-- Subtyping the fields of one present variant of a well-formed set of variants
    (`Subtype-Variants` with the same type arguments and the same present variants). -/
private theorem SubtypeM.variants_set_fields_rb {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {md : SubtypeMode} {T : String} {n : Nat} {τs υs υs' : List Ty}
    {V : List (Option (List Ty))} (hwf : (Ty.variants T τs V).WellFormed D Δ)
    (hn : n < V.length) (hlen : υs.length = υs'.length)
    (hpt : ∀ k (hk : k < υs.length) (hk' : k < υs'.length), SubtypeM D Δ Γ Α md υs[k] υs'[k]) :
    SubtypeM D Δ Γ Α md (.variants T τs (V.set n (some υs)))
      (.variants T τs (V.set n (some υs'))) := by
  obtain ⟨-, ⟨T_d, hd, hτlen, hlenV, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
  have h₁ : Variants.lookup (V.set n (some υs)) n = some υs := by
    simp [Variants.lookup, hn]
  have h₂ : Variants.lookup (V.set n (some υs')) n = some υs' := by
    simp [Variants.lookup, hn]
  have hne : ∀ {m : Nat} {x : Option (List Ty)}, m ≠ n →
      Variants.lookup (V.set n x) m = Variants.lookup V m := fun hmn => by
    simp only [Variants.lookup, List.getElem?_set_ne (Ne.symm hmn)]
  refine .variants rfl rfl hd rfl hτlen.symm (fun _ _ => .refl)
    (by simp only [List.length_set]) (by simp only [List.length_set, hlenV])
    ?_ ?_ ?_ rfl ?_ ?_
  · intro m hm
    by_cases hmn : m = n
    · subst hmn
      rw [h₂]
      exact Option.some_ne_none _
    · rw [hne hmn] at hm ⊢
      exact hm
  · intro m μs μs' ⟨hμ, hμ'⟩
    by_cases hmn : m = n
    · subst hmn
      rw [h₁] at hμ
      rw [h₂] at hμ'
      cases hμ
      cases hμ'
      exact hlen
    · rw [hne hmn] at hμ hμ'
      rw [hμ] at hμ'
      cases hμ'
      rfl
  · intro m μs μs' ⟨hμ, hμ'⟩ k hk hk'
    by_cases hmn : m = n
    · subst hmn
      rw [h₁] at hμ
      rw [h₂] at hμ'
      cases hμ
      cases hμ'
      exact hpt k hk hk'
    · rw [hne hmn] at hμ hμ'
      rw [hμ] at hμ'
      cases hμ'
      exact .refl
  · intro m μs' ⟨hμ, hμ'⟩
    by_cases hmn : m = n
    · subst hmn
      rw [h₁] at hμ
      cases hμ
    · rw [hne hmn] at hμ hμ'
      rw [hμ] at hμ'
      cases hμ'
  · intro m μs' ⟨hμ, hμ'⟩
    by_cases hmn : m = n
    · subst hmn
      rw [h₁] at hμ
      cases hμ
    · rw [hne hmn] at hμ hμ'
      rw [hμ] at hμ'
      cases hμ'

/-- **Replacing a node by a subtype of it** along congruence positions (`Value.ReplaceIn`) gives
    a subtype of the original (the congruences at every index, siblings Refl). -/
theorem SubtypeTF.replaceIn_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ u w σ'}, Ty.ReplaceIn σ u w σ' → σ.WellFormed D Δ →
      (∀ Α, SubtypeTF D Δ Γ Α w u) → ∀ {Α : LftSet}, SubtypeTF D Δ Γ Α σ' σ := by
  intro σ u w σ' hrep
  induction hrep with
  | nil => exact fun _ hleaf Α => hleaf Α
  | keep => exact fun _ _ _ => .refl rfl
  | box hrep ih =>
      exact fun hwf hleaf Α => .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hwf) hleaf)
  | @mutBorrow α τ_p τ_c τ'_c u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, hwfp, hwf₁, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcl
      exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl) (ih hwf₁ hleaf) hwfp
  | @mutLoan α τ τ' u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨hwf₁, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcl
      exact .mutLoan rfl rfl (BC.LftLe.reflOld rfl) (ih hwf₁ hleaf)
  | @shrLoan α τ τ' u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨hwf₁, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcl
      exact .shrLoan rfl rfl (BC.LftLe.reflOld rfl) (ih hwf₁ hleaf)
  | @resLoan α β τ_p τ_c τ'_c τ_f u w hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, -, hwfp, hwfc, -, hcla, hclb⟩ := Ty.WellFormed.resLoan_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_lifetime hcla
      obtain ⟨b, rfl⟩ := LftVar.closed_lifetime hclb
      exact .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl) (.refl rfl)
        (ih hwfc hleaf) (.refl rfl) hwfp
  | iteLeft hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, hwf₀, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      exact .ifThenElse rfl rfl (ih hwf₀ hleaf) (.refl rfl)
  | iteRight hrep ih =>
      intro hwf hleaf Α
      obtain ⟨-, -, hwf₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      exact .ifThenElse rfl rfl (.refl rfl) (ih hwf₁ hleaf)
  | @tuple τs i τ₀ τ₀' u w hget hrep ih =>
      intro hwf hleaf Α
      have hwf₀ : τ₀.WellFormed D Δ :=
        Ty.WellFormed.tuple_iff.mp hwf τ₀ (List.mem_of_getElem? hget)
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
      obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hwf₀ : υ.WellFormed D Δ := hwfυs υ (List.mem_of_getElem? hget)
      refine .cons rfl rfl rfl (fun _ _ => Compat.reflOld rfl) (by simp) (fun j hj => ?_)
        (fun j hj => hwfτs _ (List.getElem_mem hj))
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        have e₀ : υs[j] = υ := (List.getElem?_eq_some_iff.mp hget).2
        simp only [List.getElem_set_self, e₀]
        exact ih hwf₀ hleaf
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact .refl rfl
  | @variants T τs W n υs k υ υ' u w hn hget hrep ih =>
      intro hwf hleaf Α
      have hnW := Variants.lt_length_of_lookup hn
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      have hwf₀ : υ.WellFormed D Δ := e₀ ▸ (Ty.WellFormed.variants_inv hwf).2 n υs hn k hk
      have hW : W.set n (some υs) = W := by
        have hWn : W[n] = some υs := by
          simpa [Variants.lookup, List.getElem?_eq_getElem hnW] using hn
        rw [← hWn, List.set_getElem_self]
      have hpt : ∀ j (hj : j < (υs.set k υ').length) (hj' : j < υs.length),
          SubtypeTF D Δ Γ Α (υs.set k υ')[j] υs[j] := by
        intro j hj hj'
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self, e₀]
          exact ih hwf₀ hleaf
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact .refl rfl
      have h₁ : Variants.lookup (W.set n (some (υs.set k υ'))) n = some (υs.set k υ') := by
        simp [Variants.lookup, hnW]
      have hne : ∀ {m : Nat} {x : Option (List Ty)}, m ≠ n →
          Variants.lookup (W.set n x) m = Variants.lookup W m := fun hmn => by
        simp only [Variants.lookup, List.getElem?_set_ne (Ne.symm hmn)]
      have hcore : Subtype D Δ Γ Α (.variants T τs (W.set n (some (υs.set k υ'))))
          (.variants T τs W) := by
        have h := SubtypeM.variants_set_fields_rb (Γ := Γ) (Α := Α) (md := .regular) (n := n)
          (υs := υs.set k υ') (υs' := υs) hwf hnW (by simp)
          (fun j hj hj' => (hpt j hj hj').toSubtype)
        rwa [hW] at h
      refine .variants rfl rfl hcore ?_ ?_ ?_
      · intro m hm
        by_cases hmn : m = n
        · subst hmn
          rw [hn]
          exact Option.some_ne_none _
        · rwa [hne hmn] at hm
      · intro m μs μs' ⟨hμ, hμ'⟩
        by_cases hmn : m = n
        · subst hmn
          rw [h₁] at hμ
          rw [hn] at hμ'
          cases hμ
          cases hμ'
          simp
        · rw [hne hmn] at hμ
          rw [hμ] at hμ'
          cases hμ'
          rfl
      · intro m μs μs' ⟨hμ, hμ'⟩ j hj hj'
        by_cases hmn : m = n
        · subst hmn
          rw [h₁] at hμ
          rw [hn] at hμ'
          cases hμ
          cases hμ'
          exact hpt j hj hj'
        · rw [hne hmn] at hμ
          rw [hμ] at hμ'
          cases hμ'
          exact .refl rfl

/-- **`BC.Subtype.replace_botAt`** (exact-position form, v17.2 §R2.3): replacing the source's node at
    a structural path where the target has `⊥ A` by `⊥ τ_b`, with `Compat A (⊥ τ_b)`, keeps the
    subtyping, provided no mutable borrow of the target crossed by the path is dead
    (`Ty.PathLive`). -/
theorem Subtype.replace_botAt {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' u A τ_b : Ty} {P : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hrep : Ty.ReplaceAt σ P u (.bot τ_b) σ') (hτ : Ty.StructAt τ P (.bot A))
    (hc : Compat D A (.bot τ_b)) (hl : Ty.PathLive Γ τ P) : Subtype D Δ Γ Α σ' τ :=
  ((h.toTransFree hD hwfσ).replaceBot hc hrep rfl hwfτ hτ hl).toSubtype

end BorrowCheck.BC

end
