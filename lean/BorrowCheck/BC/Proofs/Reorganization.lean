import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.BC

def endLifetime (Alpha : Finset Lifetime) (α : Option Lifetime) :
    Option Lifetime :=
  if LftMem α Alpha then none else α

theorem LftLe.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {α β : Option Lifetime} (h : LftLe Γ α β) :
    LftLe (Γ.killSet Alpha)
      (endLifetime Alpha α) (endLifetime Alpha β) := by
  cases α with
  | none =>
      exact LftLe.deadLe LftDead.empty
  | some α =>
      cases β with
      | none =>
          by_cases hα : α ∈ Alpha
          · simpa [endLifetime, LftMem, hα] using
              (LftLe.refl rfl :
                LftLe (Γ.killSet Alpha) none none)
          · simpa [endLifetime, LftMem, hα] using
              (Ctx.Le.killSet_self Γ Alpha).lftLe h
      | some β =>
          by_cases hα : α ∈ Alpha
          · by_cases hβ : β ∈ Alpha
            · simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.refl rfl :
                  LftLe (Γ.killSet Alpha) none none)
            · simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.deadLe LftDead.empty :
                  LftLe (Γ.killSet Alpha) none (some β))
          · by_cases hβ : β ∈ Alpha
            · have hdead : LftDead Γ (some α) :=
                (hgroup.2.2 β hβ α h).resolve_right hα
              simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.deadLe
                  ((Ctx.Le.killSet_self Γ Alpha).lftDead hdead) :
                  LftLe (Γ.killSet Alpha) (some α) none)
            · simpa [endLifetime, LftMem, hα, hβ] using
                (Ctx.Le.killSet_self Γ Alpha).lftLe h

theorem LftDead.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    (h : LftDead Γ α) :
    LftDead (Γ.killSet Alpha) (endLifetime Alpha α) := by
  cases α with
  | none => exact LftDead.empty
  | some α =>
      by_cases hα : α ∈ Alpha
      · simpa [endLifetime, LftMem, hα] using
          (LftDead.empty : LftDead (Γ.killSet Alpha) none)
      · simpa [endLifetime, LftMem, hα] using
          (Ctx.Le.killSet_self Γ Alpha).lftDead h

structure EndCtx (Γ Δ : LftCtx) (Alpha : Finset Lifetime) : Prop where
  lftLe : ∀ {α β}, LftLe Γ α β →
    LftLe Δ (endLifetime Alpha α) (endLifetime Alpha β)
  lftDead : ∀ {α}, LftDead Γ α →
    LftDead Δ (endLifetime Alpha α)

theorem EndCtx.of_group {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha) :
    EndCtx Γ (Γ.killSet Alpha) Alpha :=
  ⟨LftLe.endLifetimes hgroup, LftDead.endLifetimes⟩

theorem EndCtx.kill {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Δ Alpha) (γ : Option Lifetime) :
    EndCtx (Γ.kill γ) (Δ.kill (endLifetime Alpha γ)) Alpha := by
  have hmem : ∀ {x : Lifetime},
      ¬ LftLive (Γ.kill γ) x →
      LftDead (Δ.kill (endLifetime Alpha γ))
        (endLifetime Alpha (some x)) := by
    intro x hx
    cases γ with
    | none =>
        exact (hctx.lftDead (LftDead.mem hx)).kill_mono _
    | some γ =>
        by_cases heq : x = γ
        · subst x
          by_cases hγ : γ ∈ Alpha
          · simpa [endLifetime, LftMem, hγ] using
              (LftDead.empty :
                LftDead (Δ.kill (endLifetime Alpha (some γ))) none)
          · simp only [endLifetime, LftMem, hγ, ↓reduceIte]
            exact LftDead.mem (by
              intro hlive
              exact hlive.2 rfl)
        · have hxΓ : ¬ LftLive Γ x :=
            fun hlive => hx ⟨hlive, heq⟩
          exact (hctx.lftDead (LftDead.mem hxΓ)).kill_mono _
  constructor
  · intro α β h
    exact LftLe.rec
      (motive_1 := fun α β _ =>
        LftLe (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun hc =>
        (hctx.lftLe (LftLe.assum (by
          simpa only [LftCtx.kill_constraints] using hc))).kill_mono _)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ih => LftLe.deadLe ih)
      (fun hx => hmem hx)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
  · intro α h
    exact LftDead.rec
      (motive_1 := fun α β _ =>
        LftLe (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun hc =>
        (hctx.lftLe (LftLe.assum (by
          simpa only [LftCtx.kill_constraints] using hc))).kill_mono _)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ih => LftLe.deadLe ih)
      (fun hx => hmem hx)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h

theorem Value.EndLifetimes.shape {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : τ.EndLifetimes Alpha τ') :
    τ'.shape = τ.shape := by
  induction τ generalizing τ' with
  | lit =>
      unfold Value.EndLifetimes at h
      subst τ'
      rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      unfold Value.EndLifetimes at h
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := h
      simp only [Value.shape, ih₀ h₀, ih₁ h₁]
  | mutBorrow α τ_p τ_c ihp ihc =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
        simp only [Value.shape, ihc hc]
      · simp only [hm, if_neg] at h
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
        simp only [Value.shape, ihc hc]
  | shrBorrow α τ ih =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simp only [Value.shape, ih hinner]
      · simp only [hm, if_neg] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simp only [Value.shape, ih hinner]
  | mutLoan α τ ih =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
      · simp only [hm, if_neg] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
  | shrLoan α τ ih =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
      · simp only [hm, if_neg] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
  | box τ ih =>
      unfold Value.EndLifetimes at h
      obtain ⟨τ', rfl, hinner⟩ := h
      simp only [Value.shape, ih hinner]
  | bot =>
      unfold Value.EndLifetimes at h
      subst τ'
      rfl

theorem Value.EndLifetimes.unique {Alpha : Finset Lifetime}
    {τ τ₀ τ₁ : Value}
    (h₀ : τ.EndLifetimes Alpha τ₀)
    (h₁ : τ.EndLifetimes Alpha τ₁) :
    τ₀ = τ₁ := by
  induction τ generalizing τ₀ τ₁ with
  | lit =>
      simp only [Value.EndLifetimes] at h₀ h₁
      subst_vars
      rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
      obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
      rw [ih₀ ha₀ hb₀, ih₁ ha₁ hb₁]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
        obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
        rw [ihp ha₀ hb₀, ihc ha₁ hb₁]
      · simp only [hm, if_neg] at h₀ h₁
        obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
        obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
        rw [ihp ha₀ hb₀, ihc ha₁ hb₁]
  | shrBorrow α τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
      · simp only [hm, if_neg] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
  | mutLoan α τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
      · simp only [hm, if_neg] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
  | shrLoan α τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
      · simp only [hm, if_neg] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
  | box τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a, rfl, ha⟩ := h₀
      obtain ⟨b, rfl, hb⟩ := h₁
      rw [ih ha hb]
  | bot =>
      simp only [Value.EndLifetimes] at h₀ h₁
      subst_vars
      rfl

theorem Value.EndLifetimes.mutBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c out : Value}
    (h : (Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha out) :
    ∃ τ'_p τ'_c,
      out = .mutBorrow (endLifetime Alpha α) τ'_p τ'_c ∧
      τ_p.EndLifetimes Alpha τ'_p ∧
      τ_c.EndLifetimes Alpha τ'_c := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
    refine ⟨τ'_p, τ'_c, ?_, hp, hc⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
    refine ⟨τ'_p, τ'_c, ?_, hp, hc⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Value.EndLifetimes.shrBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrBorrow α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .shrBorrow (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Value.EndLifetimes.mutLoan_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.mutLoan α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .mutLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Value.EndLifetimes.shrLoan_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrLoan α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .shrLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Compat.endLifetimes {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Compat τ'₀ τ'₁ :=
  Compat.ofShape (h₀.shape.trans (h.toShape.trans h₁.shape.symm))

theorem SharedSubtype.endLifetimes {Γ Δ : LftCtx}
    {Alpha : Finset Lifetime} (hctx : EndCtx Γ Δ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    SharedSubtype Δ τ'₀ τ'₁ := by
  induction h generalizing Δ τ'₀ τ'₁ with
  | refl heq =>
      subst heq
      exact .refl (h₀.unique h₁)
  | mutBorrow he₀ he₁ hle hc hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (hc.endLifetimes ha_p hb_p) (ih hctx ha_c hb_c)
  | shrBorrow he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | mutLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | shrLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | box he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a, rfl, ha⟩ := h₀
      obtain ⟨b, rfl, hb⟩ := h₁
      exact .box rfl rfl (ih hctx ha hb)
  | pair he₀ he₁ hleft hright ihleft ihright =>
      subst he₀
      subst he₁
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
      obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
      exact .pair rfl rfl
        (ihleft hctx ha₀ hb₀) (ihright hctx ha₁ hb₁)
  | bot he₀ he₁ hc =>
      subst he₀
      subst he₁
      simp only [Value.EndLifetimes] at h₁
      subst τ'₁
      exact .bot rfl rfl
        (Compat.ofShape (h₀.shape.trans hc.toShape))
  | mutBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | shrBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | mutLoanDeadLeft he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx ha h₁)
  | shrLoanLeft he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih hctx ha h₁
  | mutLoanRight he₀ he₁ hinner ih =>
      rename_i v₀ v₁ α τ τ'
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SharedSubtype.mutLoanRight
      · rfl
      · rfl
      · by_cases hm : LftMem α Alpha
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill h₀ hb
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill h₀ hb
  | shrLoanDeadRight he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanDeadRight rfl rfl
        (hctx.lftDead hdead) (ih hctx h₀ hb)

private theorem endSubtypeForget : ∀ n,
    (∀ {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
      {τ₀ τ₁ τ'₀ τ'₁ : Value},
      EndCtx Γ Δ Alpha →
      Subtype Γ τ₀ τ₁ →
      τ₀.EndLifetimes Alpha τ'₀ →
      τ₁.EndLifetimes Alpha τ'₁ →
      sizeOf τ₀ + sizeOf τ₁ < n →
      Subtype Δ τ'₀ τ'₁) ∧
    (∀ {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
      {track : Option Lifetime} {inside : Bool} {τ τ' : Value},
      EndCtx Γ Δ Alpha →
      Forgettable Γ track inside τ →
      τ.EndLifetimes Alpha τ' →
      sizeOf τ < n →
      Forgettable Δ (endLifetime Alpha track) inside τ') := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ _ _ hsize => by omega,
        fun _ _ _ hsize => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ Δ Alpha τ₀ τ₁ τ'₀ τ'₁ hctx hsub h₀ h₁ hsize
        cases hsub with
        | refl heq =>
            subst heq
            exact .refl (h₀.unique h₁)
        | mutBorrow he₀ he₁ hle hp hc =>
            subst he₀
            subst he₁
            obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
            obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .mutBorrow rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hp hb_p ha_p (by simp_all; omega))
              (ih.1 hctx hc ha_c hb_c (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hshared =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .shrBorrow rfl rfl (hctx.lftLe hle)
              (hshared.endLifetimes hctx ha hb)
        | mutLoan he₀ he₁ hle hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .mutLoan rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | shrLoan he₀ he₁ hle hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .shrLoan rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | box he₀ he₁ hinner =>
            subst he₀
            subst he₁
            simp only [Value.EndLifetimes] at h₀ h₁
            obtain ⟨a, rfl, ha⟩ := h₀
            obtain ⟨b, rfl, hb⟩ := h₁
            exact .box rfl rfl
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | pair he₀ he₁ hleft hright =>
            subst he₀
            subst he₁
            simp only [Value.EndLifetimes] at h₀ h₁
            obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
            obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
            exact .pair rfl rfl
              (ih.1 hctx hleft ha₀ hb₀ (by simp_all; omega))
              (ih.1 hctx hright ha₁ hb₁ (by simp_all; omega))
        | bot he₀ he₁ hforget hc =>
            subst he₀
            subst he₁
            simp only [Value.EndLifetimes] at h₁
            subst τ'₁
            exact .bot rfl rfl
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (Compat.ofShape (hc.toShape.trans h₀.shape.symm))
        | mutBorrowDeadRight he₁ hdead hforget hc =>
            subst he₁
            obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .mutBorrowDeadRight rfl
              (hctx.lftDead hdead)
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (hc.endLifetimes h₀ (hout₁ ▸ h₁))
        | shrBorrowDeadRight he₁ hdead hforget hc =>
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .shrBorrowDeadRight rfl
              (hctx.lftDead hdead)
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (hc.endLifetimes h₀ (hout₁ ▸ h₁))
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
            rw [hout₀]
            exact .mutLoanDeadLeft rfl rfl
              (hctx.lftDead hdead)
              (ih.1 hctx hinner ha h₁ (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
            rw [hout₀]
            exact .shrLoanDeadLeft rfl rfl
              (hctx.lftDead hdead)
              (ih.1 hctx hinner ha h₁ (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner hforget =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            apply Subtype.mutLoanRight
            · rfl
            · rfl
            · exact ih.1 (hctx.kill _) hinner h₀ hb
                (by simp_all; omega)
            · exact ih.2 hctx hforget h₀ (by simp_all; omega)
        | shrLoanRight he₀ he₁ hinner =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            apply Subtype.shrLoanRight
            · rfl
            · rfl
            · exact ih.1 hctx hinner h₀ hb (by simp_all; omega)
      · intro Γ Δ Alpha track inside τ τ' hctx hforget hend hsize
        cases hforget with
        | box hv hinner =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            obtain ⟨out, rfl, hout⟩ := hend
            exact .box rfl
              (ih.2 hctx hinner hout (by simp_all; omega))
        | pair hv hleft hright =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            obtain ⟨out₀, out₁, rfl, hout₀, hout₁⟩ := hend
            exact .pair rfl
              (ih.2 hctx hleft hout₀ (by simp_all; omega))
              (ih.2 hctx hright hout₁ (by simp_all; omega))
        | lit hv =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            subst τ'
            exact .lit rfl
        | mutBorrow hv hsub hcurrent =>
            subst hv
            obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ') hend
            rw [hout]
            exact .mutBorrow rfl
              (ih.1 (hctx.kill _) hsub hc hp (by simp_all; omega))
              (ih.2 hctx hcurrent hc (by simp_all; omega))
        | shrBorrow hv =>
            subst hv
            obtain ⟨out, hout, hinner⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ') hend
            rw [hout]
            exact .shrBorrow rfl
        | mutLoan hv hinner hallow =>
            subst hv
            obtain ⟨out, hout, houtInner⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ') hend
            rw [hout]
            exact .mutLoan rfl
              (ih.2 hctx hinner houtInner (by simp_all; omega))
              (hallow.imp_right hctx.lftDead)
        | shrLoan hv hinner hallow =>
            subst hv
            obtain ⟨out, hout, houtInner⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ') hend
            rw [hout]
            exact .shrLoan rfl
              (ih.2 hctx hinner houtInner (by simp_all; omega))
              (hallow.imp_right hctx.lftDead)
        | bot hv =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            subst τ'
            exact .bot rfl

theorem Subtype.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Subtype (Γ.killSet Alpha) τ'₀ τ'₁ :=
  (endSubtypeForget (sizeOf τ₀ + sizeOf τ₁ + 1)).1
    (EndCtx.of_group hgroup) h h₀ h₁ (by omega)

theorem SharedSubtype.endLifetimes_killSet
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    SharedSubtype (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimes (EndCtx.of_group hgroup) h₀ h₁

theorem Forgettable.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {track : Option Lifetime} {inside : Bool} {τ τ' : Value}
    (h : Forgettable Γ track inside τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable (Γ.killSet Alpha)
      (endLifetime Alpha track) inside τ' :=
  (endSubtypeForget (sizeOf τ + 1)).2
    (EndCtx.of_group hgroup) h hend (by omega)

theorem Forgettable.endLifetimes_top {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ' : Value} (h : Forgettable Γ none false τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable (Γ.killSet Alpha) none false τ' := by
  simpa [endLifetime, LftMem] using h.endLifetimes hgroup hend

end BorrowCheck.BC
