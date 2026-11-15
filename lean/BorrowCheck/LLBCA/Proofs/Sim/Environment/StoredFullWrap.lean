module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LiveFullVacuity
public import BorrowCheck.BC.Proofs.Tactics.Lemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.BC.Proofs.ReplaceBotPre

@[expose] public section

namespace BorrowCheck.BC

/-! ### `replace_botAt_pre′`: crossing facts only below the target's `⊥`

`reports/bc3-inv-bhf-hyps.md` §2.4. `SubtypeTF.replaceBot_pre` asks the crossing fact
(`Ty.BotPromisesAlong`) of every mutable borrow crossed by the whole path `P = Q ++ R`, where the
target `τ` has its `⊥` at `Q`. Above `Q` the derivation is a congruence (Subtype-MutableBorrow for
a crossed borrow), whose promise premise the replacement does not touch, so no fact is read there:
the variant below asks the crossing facts only along `R`, from the source's node at `Q`. -/

/-- Proof-only (m3): the crossing facts (`Ty.BotPromisesAlong`, from the crossing node) of the
    source's mutable borrows crossed above `Q` whose counterpart in the target is a dead mutable
    borrow — exactly where Subtype-MutableBorrow-Dead-Right can relate them, and the replaced
    source must stay forgettable (upstream `SubtypeTF.replaceBot_pre`'s `hF` route). -/
def Ty.DeadCrossingFacts (D : DeclCtx) (Γ : LftCtx) (τ_b σ τ : Ty) (Q R : PathElems) : Prop :=
  ∀ (Q₁ Q₂ : PathElems) (α : Option LftVar) (p c : Ty), Q = Q₁ ++ .deref :: Q₂ →
    Ty.StructAt σ Q₁ (.mutBorrow α p c) →
    (∃ (β : Option Lifetime) (p' c' : Ty), Ty.StructAt τ Q₁ (.mutBorrow β p' c') ∧ LftDead Γ β) →
    Ty.BotPromisesAlong D τ_b (.mutBorrow α p c) (.deref :: Q₂ ++ R)

namespace Ty.DeadCrossingFacts

variable {D : DeclCtx} {Γ : LftCtx} {τ_b : Ty} {Q R : PathElems}

theorem box {σ τ : Ty} (h : Ty.DeadCrossingFacts D Γ τ_b (.box σ) (.box τ) (.deref :: Q) R) :
    Ty.DeadCrossingFacts D Γ τ_b σ τ Q R := by
  intro Q₁ Q₂ α p c hQ hs ht
  obtain ⟨β, p', c', ht', hd⟩ := ht
  exact h (.deref :: Q₁) Q₂ α p c (by rw [hQ]; rfl) (.box hs) ⟨β, p', c', .box ht', hd⟩

theorem mutBorrow {α₀ β₀ : Option LftVar} {σ_p σ τ_p τ : Ty}
    (h : Ty.DeadCrossingFacts D Γ τ_b (.mutBorrow α₀ σ_p σ) (.mutBorrow β₀ τ_p τ) (.deref :: Q) R) :
    Ty.DeadCrossingFacts D Γ τ_b σ τ Q R := by
  intro Q₁ Q₂ α p c hQ hs ht
  obtain ⟨β, p', c', ht', hd⟩ := ht
  exact h (.deref :: Q₁) Q₂ α p c (by rw [hQ]; rfl) (.mutBorrow hs) ⟨β, p', c', .mutBorrow ht', hd⟩

theorem tuple {σs τs : List Ty} {i : Nat} {σ τ : Ty} (hσ : σs[i]? = some σ)
    (hτ : τs[i]? = some τ)
    (h : Ty.DeadCrossingFacts D Γ τ_b (.tuple σs) (.tuple τs) (.field i :: Q) R) :
    Ty.DeadCrossingFacts D Γ τ_b σ τ Q R := by
  intro Q₁ Q₂ α p c hQ hs ht
  obtain ⟨β, p', c', ht', hd⟩ := ht
  exact h (.field i :: Q₁) Q₂ α p c (by rw [hQ]; rfl) (.tuple hσ hs) ⟨β, p', c', .tuple hτ ht', hd⟩

theorem cons {T T' : String} {n n' : Nat} {σs υs τs υs' : List Ty} {k : Nat} {σ τ : Ty}
    (hσ : υs[k]? = some σ) (hτ : υs'[k]? = some τ)
    (h : Ty.DeadCrossingFacts D Γ τ_b (.cons T n σs υs) (.cons T' n' τs υs') (.field k :: Q) R) :
    Ty.DeadCrossingFacts D Γ τ_b σ τ Q R := by
  intro Q₁ Q₂ α p c hQ hs ht
  obtain ⟨β, p', c', ht', hd⟩ := ht
  exact h (.field k :: Q₁) Q₂ α p c (by rw [hQ]; rfl) (.cons hσ hs) ⟨β, p', c', .cons hτ ht', hd⟩

end Ty.DeadCrossingFacts

/-- **`SubtypeTF.replaceBot_pre'`**: `SubtypeTF.replaceBot_pre` with the crossing facts asked only
    below the target's `⊥` (`hbp`, on the source's node at `Q`). -/
theorem SubtypeTF.replaceBot_pre' {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {u τ_b : Ty} (hc : Compat D u τ_b) :
    ∀ {σ P u' w σ'}, Ty.ReplaceAt σ P u' w σ' → u' = u → w = .bot τ_b →
      σ.WellFormed D Δ → ∀ {Q R : PathElems}, P = Q ++ R →
      (∀ σ_Q, Ty.StructAt σ Q σ_Q → Ty.BotPromisesAlong D τ_b σ_Q R) →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Ty}, SubtypeTF D Δ Γ Α σ τ → τ.WellFormed D Δ →
        Ty.StructAt τ Q (.bot A) → (R = [] → Compat D A (.bot τ_b)) →
        Ty.DeadCrossingFacts D Γ τ_b σ τ Q R → SubtypeTF D Δ Γ Α σ' τ := by
  -- at `Q = []`, `SubtypeTF.replaceBot_pre` with the target's `⊥` at the root
  have base : ∀ {σ P σ'}, Ty.ReplaceAt σ P u (.bot τ_b) σ' → σ.WellFormed D Δ →
      Ty.BotPromisesAlong D τ_b σ P → ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Ty},
      SubtypeTF D Δ Γ Α σ τ → τ.WellFormed D Δ → Ty.StructAt τ [] (.bot A) →
      (P = [] → Compat D A (.bot τ_b)) → SubtypeTF D Δ Γ Α σ' τ :=
    fun hrep hwfσ hbp _ _ _ _ h hwf hst hcA =>
      SubtypeTF.replaceBot_pre hD hc hrep hwfσ hbp h hwf ⟨[], _, _, rfl, hst, hcA⟩
  intro σ P u' w σ' hrep
  induction hrep with
  | nil =>
      intro hu hwb hwfσ Q R hQR hbp Γ Α τ A h hwf hst hcA hdr
      subst hu hwb
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hQR.symm
      exact base .nil hwfσ (hbp _ .nil) h hwf hst hcA
  | @box τ₀ τ₀' u₀ w₀ P hrep ih =>
      intro hu hwb hwfσ Q R hQR hbp Γ Α τ A h hwf hst hcA hdr
      cases Q with
      | nil =>
          subst hu hwb
          simp only [List.nil_append] at hQR
          subst hQR
          exact base (.box hrep) hwfσ (hbp _ .nil) h hwf hst hcA
      | cons e Q =>
          simp only [List.cons_append, List.cons.injEq] at hQR
          obtain ⟨rfl, hQR⟩ := hQR
          have hwfσ₁ := Ty.WellFormed.box_iff.mp hwfσ
          have hbp₁ : ∀ σ_Q, Ty.StructAt τ₀ Q σ_Q → Ty.BotPromisesAlong D τ_b σ_Q R :=
            fun σ_Q hq => hbp σ_Q (.box hq)
          cases hst with
          | @box τ₁ _ _ hτ₁ =>
              have hdr₁ := hdr.box
              have hwf₁ := Ty.WellFormed.box_iff.mp hwf
              cases h with
              | refl he =>
                  cases he
                  exact .box rfl rfl (ih hu hwb hwfσ₁ hQR hbp₁ (.refl rfl) hwf₁ hτ₁ hcA hdr₁)
              | box h0 h1 hc' =>
                  cases h0
                  cases h1
                  exact .box rfl rfl (ih hu hwb hwfσ₁ hQR hbp₁ hc' hwf₁ hτ₁ hcA hdr₁)
              | _ => simp only [reduceCtorEq] at *
          | mutBorrow _ =>
              cases h with
              | mutBorrowDeadRight h1 _ _ _ hc₂ =>
                  cases h1
                  exact absurd hc₂.toShape (by simp [Ty.shape])
              | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c τ'_c u₀ w₀ P hrep ih =>
      intro hu hwb hwfσ Q R hQR hbp Γ Α τ A h hwf hst hcA hdr
      cases Q with
      | nil =>
          subst hu hwb
          simp only [List.nil_append] at hQR
          subst hQR
          exact base (.mutBorrow hrep) hwfσ (hbp _ .nil) h hwf hst hcA
      | cons e Q =>
          simp only [List.cons_append, List.cons.injEq] at hQR
          obtain ⟨rfl, hQR⟩ := hQR
          have hwfσ₁ := (Ty.WellFormed.mutBorrow_iff.mp hwfσ).2.2.1
          have hbp₁ : ∀ σ_Q, Ty.StructAt τ_c Q σ_Q → Ty.BotPromisesAlong D τ_b σ_Q R :=
            fun σ_Q hq => hbp σ_Q (.mutBorrow hq)
          cases hst with
          | @mutBorrow β τ'_p τ₁ _ _ hτ₁ =>
              have hdr₁ := hdr.mutBorrow
              obtain ⟨-, hwfp, hwf₁, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
              cases h with
              | refl he =>
                  injection he with e1 e2 e3
                  subst e1 e2 e3
                  rcases α with _ | (a | b)
                  · exact .mutBorrow (α := none) rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl)
                      (ih hu hwb hwfσ₁ hQR hbp₁ (.refl rfl) hwf₁ hτ₁ hcA hdr₁) hwfp
                  · exact .mutBorrow (α := some a) rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl)
                      (ih hu hwb hwfσ₁ hQR hbp₁ (.refl rfl) hwf₁ hτ₁ hcA hdr₁) hwfp
                  · simp [LftVar.ClosedIn] at hcl
              | mutBorrow h0 h1 hge hp hcur hw =>
                  simp only [Ty.mutBorrow.injEq] at h0 h1
                  obtain ⟨e1, rfl, rfl⟩ := h0
                  obtain ⟨e2, rfl, rfl⟩ := h1
                  subst e1 e2
                  exact .mutBorrow rfl rfl hge hp (ih hu hwb hwfσ₁ hQR hbp₁ hcur hwf₁ hτ₁ hcA hdr₁) hw
              | mutBorrowDeadRight h1 hd hf hpc hc₂ =>
                  subst hu hwb hQR
                  have hbpc := hdr [] Q _ _ _ rfl .nil ⟨_, _, _, by rw [h1]; exact .nil, hd⟩
                  exact SubtypeTF.replaceBot_pre hD hc (.mutBorrow hrep) hwfσ hbpc
                    (.mutBorrowDeadRight h1 hd hf hpc hc₂) hwf ⟨.deref :: Q, R, A, rfl, .mutBorrow hτ₁, hcA⟩
              | _ => simp only [reduceCtorEq] at *
          | box _ =>
              cases h with
              | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ τ₀' u₀ w₀ P hget hrep ih =>
      intro hu hwb hwfσ Q R hQR hbp Γ Α τ A h hwf hst hcA hdr
      cases Q with
      | nil =>
          subst hu hwb
          simp only [List.nil_append] at hQR
          subst hQR
          exact base (.tuple hget hrep) hwfσ (hbp _ .nil) h hwf hst hcA
      | cons e Q =>
          simp only [List.cons_append, List.cons.injEq] at hQR
          obtain ⟨rfl, hQR⟩ := hQR
          have hwfσ₁ := Ty.WellFormed.tuple_iff.mp hwfσ τ₀ (List.mem_of_getElem? hget)
          have hbp₁ : ∀ σ_Q, Ty.StructAt τ₀ Q σ_Q → Ty.BotPromisesAlong D τ_b σ_Q R :=
            fun σ_Q hq => hbp σ_Q (.tuple hget hq)
          cases hst with
          | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
              have hdr₁ := hdr.tuple hget hget'
              have hwf₁ : τ₁.WellFormed D Δ :=
                Ty.WellFormed.tuple_iff.mp hwf τ₁ (List.mem_of_getElem? hget')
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
                  exact ih hu hwb hwfσ₁ hQR hbp₁ h₁ hwf₁ hτ₁ hcA hdr₁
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
      intro hu hwb hwfσ Q R hQR hbp Γ Α τ A h hwf hst hcA hdr
      cases Q with
      | nil =>
          subst hu hwb
          simp only [List.nil_append] at hQR
          subst hQR
          exact base (.cons hget hrep) hwfσ (hbp _ .nil) h hwf hst hcA
      | cons e Q =>
          simp only [List.cons_append, List.cons.injEq] at hQR
          obtain ⟨rfl, hQR⟩ := hQR
          have hwfσ₁ := (Ty.WellFormed.cons_iff.mp hwfσ).2.2 υ (List.mem_of_getElem? hget)
          have hbp₁ : ∀ σ_Q, Ty.StructAt υ Q σ_Q → Ty.BotPromisesAlong D τ_b σ_Q R :=
            fun σ_Q hq => hbp σ_Q (.cons hget hq)
          cases hst with
          | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
              have hdr₁ := hdr.cons hget hget'
              obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
              have hwf₁ : υ₁.WellFormed D Δ := hwfυs υ₁ (List.mem_of_getElem? hget')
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
                  exact ih hu hwb hwfσ₁ hQR hbp₁ h₁ hwf₁ hτ₁ hcA hdr₁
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

/-- **`BC.Subtype.replace_botAt_pre′`**: the `Subtype` form of `SubtypeTF.replaceBot_pre'`. The
    target has its `⊥` at `Q`, a prefix of the replaced path `P = Q ++ R`, and the crossing facts
    are asked only along `R`, of the source's node at `Q`, and (m3) at the borrows crossed above
    `Q` whose target counterpart is dead (`Ty.DeadCrossingFacts`). -/
theorem Subtype.replace_botAt_pre' {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' u τ_b A : Ty} {Q R : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hrep : Ty.ReplaceAt σ (Q ++ R) u (.bot τ_b) σ')
    (hbp : ∀ σ_Q, Ty.StructAt σ Q σ_Q → Ty.BotPromisesAlong D τ_b σ_Q R)
    (hst : Ty.StructAt τ Q (.bot A)) (hcA : R = [] → Compat D A (.bot τ_b))
    (hc : Compat D u τ_b) (hdr : Ty.DeadCrossingFacts D Γ τ_b σ τ Q R) : Subtype D Δ Γ Α σ' τ :=
  (SubtypeTF.replaceBot_pre' hD hc hrep rfl rfl hwfσ rfl hbp (h.toTransFree hD hwfσ) hwfτ hst
    hcA hdr).toSubtype

end BorrowCheck.BC

end
