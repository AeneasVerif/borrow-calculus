module

public import BorrowCheck.BC.Proofs.ReplaceBot
public import BorrowCheck.BC.Proofs.ForgetInversion

@[expose] public section

namespace BorrowCheck.BC

/-! # Replacing a value by `⊥` below a `⊥` prefix of the target (proof lemma)

`reports/bc3-hcs-design-v17.md` Revision 8, R8.1 (a′) (prefix form). `SubtypeTF.replaceBot` asks
the target to have `⊥ A` *exactly* at the end of the structural path. Here the target may have its
`⊥ A` at any prefix `Q` of the path. At `Q` the derivation is Subtype-Bot, whose premises
(forgettability and `Compat`) are re-derived for the replaced source: forgettability through the
structural forgettability rules, where a crossed mutable borrow needs its own crossing fact
(`Value.BotPromisesAlong`), and `Compat` by congruence. No BC rule is changed. -/

/-- `τ` has a `⊥ A` at a prefix `Q` of the structural path `P`, with `Compat A (⊥ τ_b)` when
    `Q = P` (design v17.8 R8.1, `WrapCrossPre`). -/
def Ty.BotPrefix (D : DeclCtx) (τ : Ty) (P : PathElems) (τ_b : Ty) : Prop :=
  ∃ Q R A, P = Q ++ R ∧ Ty.StructAt τ Q (.bot A) ∧ (R = [] → Compat D A (.bot τ_b))

/-- Along the structural path `P` of `σ`, the promise of every mutable borrow crossed by `P` has a
    `⊥` at a prefix of the rest of `P` (`Value.BotPrefix`). -/
inductive Ty.BotPromisesAlong (D : DeclCtx) (τ_b : Ty) : Ty → PathElems → Prop
  | nil {σ : Ty} : Ty.BotPromisesAlong D τ_b σ []
  | box {τ : Ty} {P : PathElems} :
      Ty.BotPromisesAlong D τ_b τ P → Ty.BotPromisesAlong D τ_b (.box τ) (.deref :: P)
  | tuple {τs : List Ty} {i : Nat} {τ : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.BotPromisesAlong D τ_b τ P →
      Ty.BotPromisesAlong D τ_b (.tuple τs) (.field i :: P)
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.BotPromisesAlong D τ_b υ P →
      Ty.BotPromisesAlong D τ_b (.cons T n τs υs) (.field k :: P)
  | mutBorrow {α : Option LftVar} {τ_p τ_c : Ty} {P : PathElems} :
      Ty.BotPrefix D τ_p P τ_b → Ty.BotPromisesAlong D τ_b τ_c P →
      Ty.BotPromisesAlong D τ_b (.mutBorrow α τ_p τ_c) (.deref :: P)

/-- A closed borrow lifetime is a free one. -/
private theorem LftVar.closed_free {α : Option LftVar} (hcl : LftVar.ClosedIn [] α) :
    ∃ a : Option Lifetime, (a : Option LftVar) = α := by
  rcases α with _ | (x | ⟨d, i⟩)
  · exact ⟨none, rfl⟩
  · exact ⟨some x, rfl⟩
  · simp [LftVar.ClosedIn] at hcl

/-- **A structural replacement by a compatible node is compatible** (Compat congruence). -/
theorem Ty.ReplaceAt.compat {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ P u w σ'}, Ty.ReplaceAt σ P u w σ' → σ.WellFormed D Δ → Compat D u w →
      Compat D σ σ' := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hc => hc
  | box _ ih => exact fun hwf hc => .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hwf) hc)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hwf hc
      have h₁ := ih (Ty.WellFormed.tuple_iff.mp hwf τ (List.mem_of_getElem? hget)) hc
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        have e₀ : τs[j] = τ := (List.getElem?_eq_some_iff.mp hget).2
        simp only [List.getElem_set_self, e₀]
        exact h₁
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact .reflOld rfl
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hwf hc
      obtain ⟨-, ⟨T_d, hT, hτ, hn, hlen, hcomp⟩, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have h₁ := ih (hwfυs υ (List.mem_of_getElem? hget)) hc
      have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
      have hA : Compat D (.cons T n τs υs)
          (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) :=
        .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .reflOld rfl) hn rfl hlen.symm
          (fun j hj => .symm (hcomp j (hlen ▸ hj) hj)) hτ.symm
      have hB : Compat D (.cons T n τs (υs.set k υ'))
          (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) := by
        refine .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .reflOld rfl) hn rfl
          (by simp [hlen]) (fun j hj => ?_) hτ.symm
        have hj' : j < υs.length := by simpa using hj
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          have h₂ := hcomp j (hlen ▸ hj') hj'
          rw [e₀] at h₂
          exact .trans (.symm h₁) (.symm h₂)
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact .symm (hcomp j (hlen ▸ hj') hj')
      exact .trans hA (.symm hB)
  | @mutBorrow α τ_p τ_c τ'_c u w P _ ih =>
      intro hwf hc
      obtain ⟨-, -, hwf₁, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_free hcl
      exact .mutBorrow rfl rfl (.reflOld rfl) (ih hwf₁ hc)

/-- The prefix transfer at paths shorter than `n` (the induction hypothesis of
    `SubtypeTF.replaceBot_pre`). -/
private def ReplaceBotPreBelow (D : DeclCtx) (Δ : TyVarCtx) (u τ_b : Ty) (n : Nat) : Prop :=
  ∀ {σ : Ty} {P : PathElems} {σ' : Ty}, P.length < n →
    Ty.ReplaceAt σ P u (.bot τ_b) σ' → σ.WellFormed D Δ → Ty.BotPromisesAlong D τ_b σ P →
    ∀ {Γ : LftCtx} {Α : LftSet} {τ : Ty}, SubtypeTF D Δ Γ Α σ τ → τ.WellFormed D Δ →
      τ.BotPrefix D P τ_b → SubtypeTF D Δ Γ Α σ' τ

/-- **Forgettability survives a structural replacement by `⊥`**, given the prefix transfer at
    every crossed mutable borrow (whose current must stay below its promise). -/
private theorem Forgettable.replaceBot_aux {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {u τ_b : Ty} {n : Nat} (hS : ReplaceBotPreBelow D Δ u τ_b n) :
    ∀ {σ P u' w σ'}, Ty.ReplaceAt σ P u' w σ' → u' = u → w = .bot τ_b → P.length ≤ n →
      σ.WellFormed D Δ → Ty.BotPromisesAlong D τ_b σ P →
      ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}, Forgettable D Δ Γ Α inside σ →
        Forgettable D Δ Γ Α inside σ' := by
  intro σ P u' w σ' hrep
  induction hrep with
  | nil =>
      intro _ hwb _ _ _ Γ Α inside _
      subst hwb
      exact .bot rfl
  | @box τ₀ τ₀' u₀ w₀ P hrep ih =>
      intro hu hwb hlen hwf hbp Γ Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [ForgetHead] at hh
      cases hbp with
      | box hbp' =>
          exact .box rfl (ih hu hwb (by simp at hlen; omega) (Ty.WellFormed.box_iff.mp hwf)
            hbp' hh)
  | @tuple τs i τ₀ τ₀' u₀ w₀ P hget hrep ih =>
      intro hu hwb hlen hwf hbp Γ Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [ForgetHead] at hh
      cases hbp with
      | @tuple _ _ τ₁ _ hget' hbp' =>
          rw [hget] at hget'
          cases hget'
          have h₁ := ih hu hwb (by simp at hlen; omega)
            (Ty.WellFormed.tuple_iff.mp hwf τ₀ (List.mem_of_getElem? hget)) hbp'
            (hh τ₀ (List.mem_of_getElem? hget))
          refine .tuple rfl fun j hj => ?_
          have hj' : j < τs.length := by simpa using hj
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            exact h₁
          · simp only [List.getElem_set_ne (Ne.symm hji)]
            exact hh _ (List.getElem_mem hj')
  | @cons T n' τs υs k υ υ' u₀ w₀ P hget hrep ih =>
      intro hu hwb hlen hwf hbp Γ Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hτ, hn, hlenυ, -⟩, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hlenυ' : υs.length = (T_d.ctor n').fields.length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hlenυ.symm
      cases hbp with
      | @cons _ _ _ _ _ υ₁ _ hget' hbp' =>
          rw [hget] at hget'
          cases hget'
          have h₁ := ih hu hwb (by simp at hlen; omega) (hwfυs υ (List.mem_of_getElem? hget))
            hbp' (hh υ (List.mem_of_getElem? hget))
          refine .cons rfl hT hτ hn (by simpa using hlenυ') fun j hj => ?_
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact h₁
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hh _ (List.getElem_mem hj')
  | @mutBorrow α τ_p τ_c τ'_c u₀ w₀ P hrep ih =>
      intro hu hwb hlen hwf hbp Γ Α inside hf
      obtain ⟨-, hwfp, hwfc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ := LftVar.closed_free hcl
      obtain ⟨hsub, hfc⟩ := hf.mutBorrow_inv hD hwf
      cases hbp with
      | mutBorrow hpre hbp' =>
          subst hu hwb
          have hlt : P.length < n := by simp at hlen; omega
          have hsub' := hS hlt hrep hwfc hbp' (hsub.toTransFree hD hwfc) hwfp hpre
          exact .mutBorrow rfl hsub'.toSubtype (ih rfl rfl (by omega) hwfc hbp' hfc)

/-- The forgettability transfer at paths of length at most `n`. -/
private def ForgetReplaceBotUpTo (D : DeclCtx) (Δ : TyVarCtx) (u τ_b : Ty) (n : Nat) : Prop :=
  ∀ {σ : Ty} {P : PathElems} {σ' : Ty}, P.length ≤ n →
    Ty.ReplaceAt σ P u (.bot τ_b) σ' → σ.WellFormed D Δ → Ty.BotPromisesAlong D τ_b σ P →
    ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}, Forgettable D Δ Γ Α inside σ →
      Forgettable D Δ Γ Α inside σ'

/-- **The strict case**: the target is `⊥ A` above a non-empty structural path of the source, so
    the derivation is Subtype-Bot, whose premises are re-derived for the replaced source. -/
private theorem SubtypeTF.replaceBot_botTarget {D : DeclCtx} {Δ : TyVarCtx} {u τ_b : Ty}
    {n : Nat} (hcu : Compat D u (.bot τ_b)) (hF : ForgetReplaceBotUpTo D Δ u τ_b n)
    {σ : Ty} {P : PathElems} {σ' : Ty} (hrep : Ty.ReplaceAt σ P u (.bot τ_b) σ')
    (hP : P ≠ []) (hlen : P.length ≤ n) (hwf : σ.WellFormed D Δ)
    (hbp : Ty.BotPromisesAlong D τ_b σ P) {Γ : LftCtx} {Α : LftSet} {A : Ty}
    (h : SubtypeTF D Δ Γ Α σ (.bot A)) : SubtypeTF D Δ Γ Α σ' (.bot A) := by
  cases h with
  | bot h0 h1 hf hc hwfA =>
      cases h0
      cases h1
      exact .bot rfl rfl (hF hlen hrep hwf hbp hf) (.trans hc (hrep.compat hwf hcu)) hwfA
  | _ =>
      cases hrep with
      | nil => exact absurd rfl hP
      | _ => simp_all

/-- `BotPrefix` at the root. -/
private theorem Ty.BotPrefix.nil_inv {D : DeclCtx} {τ τ_b : Ty}
    (h : τ.BotPrefix D [] τ_b) : ∃ A, τ = .bot A ∧ Compat D A (.bot τ_b) := by
  obtain ⟨Q, R, A, hQR, hst, hc⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hQR.symm
  cases hst
  exact ⟨A, rfl, hc rfl⟩

/-- `BotPrefix` below a non-empty path: either the `⊥` is at the root, or the root is structural
    and the child at the first element has a `BotPrefix` of the rest. -/
private theorem Ty.BotPrefix.cons_inv {D : DeclCtx} {τ τ_b : Ty} {e : PathElem}
    {P : PathElems} (h : τ.BotPrefix D (e :: P) τ_b) :
    (∃ A, τ = .bot A) ∨ ∃ Q R A, P = Q ++ R ∧ Ty.StructAt τ (e :: Q) (.bot A) ∧
      (R = [] → Compat D A (.bot τ_b)) := by
  obtain ⟨Q, R, A, hQR, hst, hc⟩ := h
  cases Q with
  | nil =>
      cases hst
      exact .inl ⟨A, rfl⟩
  | cons e' Q =>
      simp only [List.cons_append, List.cons.injEq] at hQR
      obtain ⟨rfl, rfl⟩ := hQR
      exact .inr ⟨Q, R, A, rfl, hst, hc⟩

/-- **The prefix transfer at paths of length at most `n`**, from the forgettability transfer
    there. -/
private theorem SubtypeTF.replaceBot_pre_aux {D : DeclCtx} {Δ : TyVarCtx} {u τ_b : Ty}
    {n : Nat} (hcu : Compat D u (.bot τ_b)) (hF : ForgetReplaceBotUpTo D Δ u τ_b n) :
    ∀ {σ P u' w σ'}, Ty.ReplaceAt σ P u' w σ' → u' = u → w = .bot τ_b → P.length ≤ n →
      σ.WellFormed D Δ → Ty.BotPromisesAlong D τ_b σ P →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ : Ty}, SubtypeTF D Δ Γ Α σ τ → τ.WellFormed D Δ →
        τ.BotPrefix D P τ_b → SubtypeTF D Δ Γ Α σ' τ := by
  intro σ P u' w σ' hrep
  induction hrep with
  | nil =>
      intro _ hwb _ _ _ Γ Α τ _ hwf hpre
      subst hwb
      obtain ⟨A, rfl, hc⟩ := hpre.nil_inv
      exact .bot rfl rfl (.bot rfl) hc (Ty.WellFormed.bot_iff.mp hwf)
  | @box τ₀ τ₀' u₀ w₀ P hrep ih =>
      intro hu hwb hlen hwfσ hbp Γ Α τ h hwf hpre
      rcases hpre.cons_inv with ⟨A, rfl⟩ | ⟨Q, R, A, hQR, hst, hc⟩
      · subst hu hwb
        exact SubtypeTF.replaceBot_botTarget hcu hF (.box hrep) (by simp) hlen hwfσ hbp h
      · have hwfσ₁ := Ty.WellFormed.box_iff.mp hwfσ
        have hlen₁ : P.length ≤ n := by simp at hlen; omega
        cases hbp with
        | box hbp' =>
            cases hst with
            | @box τ₁ _ _ hτ₁ =>
                have hwf₁ := Ty.WellFormed.box_iff.mp hwf
                have hpre₁ : τ₁.BotPrefix D P τ_b := ⟨Q, R, A, hQR, hτ₁, hc⟩
                cases h with
                | refl he =>
                    cases he
                    exact .box rfl rfl (ih hu hwb hlen₁ hwfσ₁ hbp' (.refl rfl) hwf₁ hpre₁)
                | box h0 h1 hc' =>
                    cases h0
                    cases h1
                    exact .box rfl rfl (ih hu hwb hlen₁ hwfσ₁ hbp' hc' hwf₁ hpre₁)
                | _ => simp only [reduceCtorEq] at *
            | mutBorrow _ =>
                cases h with
                | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
                | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c τ'_c u₀ w₀ P hrep ih =>
      intro hu hwb hlen hwfσ hbp Γ Α τ h hwf hpre
      rcases hpre.cons_inv with ⟨A, rfl⟩ | ⟨Q, R, A, hQR, hst, hc⟩
      · subst hu hwb
        exact SubtypeTF.replaceBot_botTarget hcu hF (.mutBorrow hrep) (by simp) hlen hwfσ hbp h
      · have hwfσ₁ := (Ty.WellFormed.mutBorrow_iff.mp hwfσ).2.2.1
        have hlen₁ : P.length ≤ n := by simp at hlen; omega
        cases hbp with
        | mutBorrow hbp₀ hbp' =>
            cases hst with
            | @mutBorrow β τ'_p τ₁ _ _ hτ₁ =>
                obtain ⟨-, hwfp, hwf₁, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
                have hpre₁ : τ₁.BotPrefix D P τ_b := ⟨Q, R, A, hQR, hτ₁, hc⟩
                cases h with
                | refl he =>
                    injection he with e1 e2 e3
                    subst e1 e2 e3
                    obtain ⟨a, rfl⟩ := LftVar.closed_free hcl
                    exact .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl)
                      (ih hu hwb hlen₁ hwfσ₁ hbp' (.refl rfl) hwf₁ hpre₁) hwfp
                | mutBorrow h0 h1 hge hp hcur hw =>
                    simp only [Ty.mutBorrow.injEq] at h0 h1
                    obtain ⟨e1, rfl, rfl⟩ := h0
                    obtain ⟨e2, rfl, rfl⟩ := h1
                    subst e1 e2
                    exact .mutBorrow rfl rfl hge hp (ih hu hwb hlen₁ hwfσ₁ hbp' hcur hwf₁ hpre₁) hw
                | mutBorrowDeadRight h1 hd hf hpc hc' =>
                    subst hu hwb
                    have hrep' : Ty.ReplaceAt (.mutBorrow α τ_p τ_c) (.deref :: P) u₀ (.bot τ_b)
                        (.mutBorrow α τ_p τ'_c) := .mutBorrow hrep
                    have hcσ := hrep'.compat hwfσ hcu
                    exact .mutBorrowDeadRight h1 hd (hF hlen hrep' hwfσ (.mutBorrow hbp₀ hbp') hf)
                      hpc (.trans (.symm hcσ) hc')
                | _ => simp only [reduceCtorEq] at *
            | box _ =>
                cases h with
                | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ τ₀' u₀ w₀ P hget hrep ih =>
      intro hu hwb hlen hwfσ hbp Γ Α τ h hwf hpre
      rcases hpre.cons_inv with ⟨A, rfl⟩ | ⟨Q, R, A, hQR, hst, hc⟩
      · subst hu hwb
        exact SubtypeTF.replaceBot_botTarget hcu hF (.tuple hget hrep) (by simp) hlen hwfσ hbp h
      · have hwfσ₁ := Ty.WellFormed.tuple_iff.mp hwfσ τ₀ (List.mem_of_getElem? hget)
        have hlen₁ : P.length ≤ n := by simp at hlen; omega
        cases hbp with
        | @tuple _ _ τ₂ _ hget₂ hbp' =>
            rw [hget] at hget₂
            cases hget₂
            cases hst with
            | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
                have hwf₁ : τ₁.WellFormed D Δ :=
                  Ty.WellFormed.tuple_iff.mp hwf τ₁ (List.mem_of_getElem? hget')
                have hpre₁ : τ₁.BotPrefix D P τ_b := ⟨Q, R, A, hQR, hτ₁, hc⟩
                have key : ∀ (hlen : τs.length = τs'.length), SubtypeTF D Δ Γ Α τ₀ τ₁ →
                    (∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] (τs'[j]'(hlen ▸ hj))) →
                    SubtypeTF D Δ Γ Α (.tuple (τs.set i τ₀')) (.tuple τs') := by
                  intro hlenτ h₁ hall
                  refine .tuple rfl rfl (by simpa using hlenτ) fun j hj => ?_
                  have hj' : j < τs.length := by simpa using hj
                  by_cases hji : j = i
                  · subst hji
                    have e₁ : τs'[j]'(hlenτ ▸ hj') = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
                    simp only [List.getElem_set_self, e₁]
                    exact ih hu hwb hlen₁ hwfσ₁ hbp' h₁ hwf₁ hpre₁
                  · simp only [List.getElem_set_ne (Ne.symm hji)]
                    exact hall j hj'
                cases h with
                | refl he =>
                    cases he
                    rw [hget] at hget'
                    cases hget'
                    exact key rfl (.refl rfl) fun j hj => .refl rfl
                | tuple h0 h1 hlenτ hall =>
                    cases h0
                    cases h1
                    have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
                    have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
                    have e₁ : τs'[i]'(hlenτ ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
                    have h₁ := hall i hi
                    rw [e₀, e₁] at h₁
                    exact key hlenτ h₁ hall
                | _ => simp only [reduceCtorEq] at *
            | cons _ _ =>
                cases h with
                | _ => simp only [reduceCtorEq] at *
  | @cons T n' τs υs k υ υ' u₀ w₀ P hget hrep ih =>
      intro hu hwb hlen hwfσ hbp Γ Α τ h hwf hpre
      rcases hpre.cons_inv with ⟨A, rfl⟩ | ⟨Q, R, A, hQR, hst, hc⟩
      · subst hu hwb
        exact SubtypeTF.replaceBot_botTarget hcu hF (.cons hget hrep) (by simp) hlen hwfσ hbp h
      · have hwfσ₁ := (Ty.WellFormed.cons_iff.mp hwfσ).2.2 υ (List.mem_of_getElem? hget)
        have hlen₁ : P.length ≤ n := by simp at hlen; omega
        cases hbp with
        | @cons _ _ _ _ _ υ₂ _ hget₂ hbp' =>
            rw [hget] at hget₂
            cases hget₂
            cases hst with
            | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
                obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
                have hwf₁ : υ₁.WellFormed D Δ := hwfυs υ₁ (List.mem_of_getElem? hget')
                have hpre₁ : υ₁.BotPrefix D P τ_b := ⟨Q, R, A, hQR, hτ₁, hc⟩
                have key : ∀ (hlenτ : τs.length = τs'.length)
                    (hc' : ∀ j (hj : j < τs.length), Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
                    (hlenυ : υs.length = υs'.length), SubtypeTF D Δ Γ Α υ υ₁ →
                    (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] (υs'[j]'(hlenυ ▸ hj))) →
                    SubtypeTF D Δ Γ Α (.cons T n' τs (υs.set k υ')) (.cons T n' τs' υs') := by
                  intro hlenτ hc' hlenυ h₁ hall
                  refine .cons rfl rfl hlenτ hc' (by simpa using hlenυ) (fun j hj => ?_)
                    (fun j hj => hwfτs _ (List.getElem_mem hj))
                  have hj' : j < υs.length := by simpa using hj
                  by_cases hjk : j = k
                  · subst hjk
                    have e₁ : υs'[j]'(hlenυ ▸ hj') = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
                    simp only [List.getElem_set_self, e₁]
                    exact ih hu hwb hlen₁ hwfσ₁ hbp' h₁ hwf₁ hpre₁
                  · simp only [List.getElem_set_ne (Ne.symm hjk)]
                    exact hall j hj'
                cases h with
                | refl he =>
                    cases he
                    rw [hget] at hget'
                    cases hget'
                    exact key rfl (fun _ _ => .reflOld rfl) rfl (.refl rfl) fun j hj => .refl rfl
                | cons h0 h1 hlenτ hc' hlenυ hall hw =>
                    cases h0
                    cases h1
                    have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
                    have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
                    have e₁ : υs'[k]'(hlenυ ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
                    have h₁ := hall k hk
                    rw [e₀, e₁] at h₁
                    exact key hlenτ hc' hlenυ h₁ hall
                | _ => simp only [reduceCtorEq] at *
            | tuple _ _ =>
                cases h with
                | _ => simp only [reduceCtorEq] at *

/-- **`SubtypeTF.replaceBot_pre`** (design v17.8 R8.1 (a′)): replacing the source's node `u` at a
    structural path `P` by `⊥ τ_b` (with `Compat u τ_b`) keeps the trans-free subtyping, when the
    target has a `⊥` at some prefix of `P` (`Value.BotPrefix`, compatible with `⊥ τ_b` if the
    prefix is `P` itself) and so does the promise of every mutable borrow of the source crossed by
    `P`, at a prefix of the rest (`Value.BotPromisesAlong`). -/
theorem SubtypeTF.replaceBot_pre {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {u τ_b σ σ' : Ty} {P : PathElems} (hc : Compat D u τ_b)
    (hrep : Ty.ReplaceAt σ P u (.bot τ_b) σ') (hwfσ : σ.WellFormed D Δ)
    (hbp : Ty.BotPromisesAlong D τ_b σ P) {Γ : LftCtx} {Α : LftSet} {τ : Ty}
    (h : SubtypeTF D Δ Γ Α σ τ) (hwf : τ.WellFormed D Δ) (hpre : τ.BotPrefix D P τ_b) :
    SubtypeTF D Δ Γ Α σ' τ := by
  have hcu : Compat D u (.bot τ_b) := .symm (.bot rfl (.symm hc))
  have hall : ∀ n, ReplaceBotPreBelow D Δ u τ_b (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        have hS : ReplaceBotPreBelow D Δ u τ_b n := by
          intro σ P σ' hlt
          cases n with
          | zero => omega
          | succ m => exact ih m (by omega) hlt
        have hF : ForgetReplaceBotUpTo D Δ u τ_b n := by
          intro σ P σ' hlen hrep hwf hbp Γ Α inside hf
          exact Forgettable.replaceBot_aux hD hS hrep rfl rfl hlen hwf hbp hf
        intro σ P σ' hlt hrep hwf hbp Γ Α τ h hwfτ hpre
        exact SubtypeTF.replaceBot_pre_aux hcu hF hrep rfl rfl (by omega) hwf hbp h hwfτ hpre
  exact hall P.length (by omega) hrep hwfσ hbp h hwf hpre

/-- **`BC.Subtype.replace_botAt_pre`**: the `Subtype` form of `SubtypeTF.replaceBot_pre`. -/
theorem Subtype.replace_botAt_pre {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' u τ_b : Ty} {P : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hrep : Ty.ReplaceAt σ P u (.bot τ_b) σ') (hbp : Ty.BotPromisesAlong D τ_b σ P)
    (hpre : τ.BotPrefix D P τ_b) (hc : Compat D u τ_b) : Subtype D Δ Γ Α σ' τ :=
  (SubtypeTF.replaceBot_pre hD hc hrep hwfσ hbp (h.toTransFree hD hwfσ) hwfτ hpre).toSubtype

end BorrowCheck.BC

end
