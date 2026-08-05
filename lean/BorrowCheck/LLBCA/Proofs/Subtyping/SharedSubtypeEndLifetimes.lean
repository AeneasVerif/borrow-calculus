import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.BC.Proofs.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private structure SharedEndCtx (Γ Δ : LftCtx)
    (Alpha : Finset Lifetime) : Prop where
  endCtx : BC.EndCtx Γ Δ Alpha
  endedDead : ∀ α ∈ Alpha, BC.LftDead Δ (some α)

private theorem SharedEndCtx.ofGroup
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    SharedEndCtx Γ (Γ.killSet Alpha) Alpha where
  endCtx := BC.EndCtx.of_group hgroup
  endedDead := by
    intro α hα
    exact BC.LftDead.mem (by
      simp [BC.LftLive, BC.LftCtx.killSet, hα])

private theorem SharedEndCtx.kill
    {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Δ Alpha) (α : Option Lifetime) :
    SharedEndCtx (Γ.kill α)
      (Δ.kill (BC.endLifetime Alpha α)) Alpha where
  endCtx := hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    exact (hctx.endedDead β hβ).kill_mono _

private theorem SharedEndCtx.lftLeLeft
    {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Δ Alpha)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Δ (BC.endLifetime Alpha α) β := by
  cases β with
  | none => exact hctx.endCtx.lftLe h
  | some β =>
      by_cases hβ : β ∈ Alpha
      · have hmapped := hctx.endCtx.lftLe h
        have hdead :
            BC.LftDead Δ (BC.endLifetime Alpha α) := by
          exact BC.LftDead.leDead BC.LftDead.empty (by
            simpa [BC.endLifetime, BC.LftMem, hβ] using hmapped)
        exact BC.LftLe.deadLe hdead
      · simpa [BC.endLifetime, BC.LftMem, hβ] using
          hctx.endCtx.lftLe h

private theorem SharedEndCtx.lftLeRight
    {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Δ Alpha)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Δ α (BC.endLifetime Alpha β) := by
  cases α with
  | none => exact BC.LftLe.deadLe BC.LftDead.empty
  | some α =>
      by_cases hα : α ∈ Alpha
      · exact BC.LftLe.deadLe (hctx.endedDead α hα)
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          hctx.endCtx.lftLe h

private theorem List.Forall₂.exists_of_mem_left
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons hxy hrest ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, by simp, hxy⟩
      · obtain ⟨y, hy, hrel⟩ := ih hx
        exact ⟨y, by simp [hy], hrel⟩

private theorem latestFuture_shape_end
    {Alpha : Finset Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes Alpha τ'_f)
    (hs : List.Forall₂ (BC.Value.EndLifetimes Alpha) τs τs') :
    (latestFuture τ_f τs).shape = (latestFuture τ'_f τs').shape := by
  induction hs generalizing τ_f τ'_f with
  | nil => exact hf.shape.symm
  | cons hhead htail ih =>
      exact ih hhead

private theorem Value.EndLifetimes.toBCShape
    {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes Alpha v' →
      v.toBC.shape = v'.toBC.shape
  | .lit _, _, h => by
      simp only [Value.EndLifetimes] at h
      cases h
      rfl
  | .pair v₀ v₁, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨v'₀, v'₁, rfl, h₀, h₁⟩ := h
      simp [Value.toBC, BC.Value.shape,
        Value.EndLifetimes.toBCShape h₀,
        Value.EndLifetimes.toBCShape h₁]
  | .mutLoan _ _ _ τ_f τs, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_f, τs', rfl, hf, hs⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact latestFuture_shape_end hf hs
  | .mutBorrow _ _ _ _ _, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_p, v'_c, rfl, hp, hc⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm
        (Value.EndLifetimes.toBCShape hc)
  | .deadMutBorrow _ _ _ none, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | .deadMutBorrow _ _ _ (some _), _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_p, τ'_c, v'_inner, rfl, hp, hc, hinner⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | .virtualMutLoan _ _ _ τ_f τs, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨v'_inner, τ'_f, τs', rfl, hinner, hf, hs⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact latestFuture_shape_end hf hs
  | .fakeMutLoan _ _, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨v'_inner, rfl, hinner⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact Value.EndLifetimes.toBCShape hinner
  | .shrLoan _ _ _, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨v'_inner, rfl, hinner⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact Value.EndLifetimes.toBCShape hinner
  | .shrBorrow _ _ _ _ _ _, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'₀, τ'_b, rfl, h₀, hb⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.shrBorrow hb.shape.symm
  | .deadShrBorrow _ _ none, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_b, rfl, hb⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.shrBorrow hb.shape.symm
  | .deadShrBorrow _ _ (some _), _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨τ'_b, v'_inner, rfl, hb, hinner⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.shrBorrow hb.shape.symm
  | .box _, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨v'_inner, rfl, hinner⟩ := h
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.box
        (Value.EndLifetimes.toBCShape hinner)
  | .bot none _, _, h => by
      simp only [Value.EndLifetimes] at h
      cases h
      rfl
  | .bot (some _) _, _, h => by
      simp only [Value.EndLifetimes] at h
      obtain ⟨v'_inner, rfl, hinner⟩ := h
      rfl

private theorem CompatType.endLifetimes
    {Alpha : Finset Lifetime} {v v' : Value} {τ τ' : BC.Value}
    (hcompat : CompatType v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    CompatType v' τ' := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  refine ⟨v'.toBC, ToBC.total v', BC.Compat.ofShape ?_⟩
  exact hendv.toBCShape.symm.trans
    ((congrArg BC.Value.shape hto.toBC_eq).trans
      (hcompat.toShape.trans hend.shape.symm))

private theorem CompatType.endValue
    {Alpha : Finset Lifetime} {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType v τ)
    (hendv : v.EndLifetimes Alpha v') :
    CompatType v' τ := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  refine ⟨v'.toBC, ToBC.total v', BC.Compat.ofShape ?_⟩
  exact hendv.toBCShape.symm.trans
    ((congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape)

/-- LLBCα shared typing is preserved when an endable lifetime group is ended
    in the observed BC type. -/
private theorem SharedSubtypeVT.endLifetimesCtx
    {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Δ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT Γ v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    SharedSubtypeVT Δ v' τ' := by
  revert v' τ'
  induction hty generalizing Δ with
  | lit hv hτ =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      simp only [Value.EndLifetimes] at hendv
      subst v'
      subst τ'
      exact .lit rfl rfl
  | pair hv hτ hleft hright ihleft ihright =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'₁, v'₂, rfl, hendv₁, hendv₂⟩ := hendv
      obtain ⟨τ'₁, τ'₂, rfl, hendτ₁, hendτ₂⟩ := hend
      exact .pair rfl rfl
        (ihleft hctx hendv₁ hendτ₁)
        (ihright hctx hendv₂ hendτ₂)
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ''_p, v'_c, rfl, hendp, hendc⟩ := hendv
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      exact .mutBorrow rfl rfl
        (hctx.lftLeLeft hα)
        (hpromise.endLifetimes hendp hendp')
        (ih hctx hendc hendc')
  | @deadMutBorrow Γ₀ v₀ τ₀ α β τ_p τ'_p τ_c τ'_c
      v_inner hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      cases v_inner with
      | none =>
          simp only [Value.EndLifetimes] at hendv
          obtain ⟨τ''_p, τ''_c, rfl, hendp, hendc⟩ := hendv
          exact .deadMutBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hpromise.endLifetimes hendp hendp')
            (hcurrent.endLifetimes hctx.endCtx hendc hendc')
      | some v_inner =>
          simp only [Value.EndLifetimes] at hendv
          obtain ⟨τ''_p, τ''_c, v'_inner, rfl,
            hendp, hendc, hendInner⟩ := hendv
          exact .deadMutBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hpromise.endLifetimes hendp hendp')
            (hcurrent.endLifetimes hctx.endCtx hendc hendc')
  | deadMutBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'_p, τ'_c, v'_inner, rfl,
        hendp, hendc, hendInner⟩ := hendv
      exact .deadMutBorrowSkip rfl (ih hctx hendInner hend)
  | shrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ := hendv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      exact .shrBorrow rfl rfl
        (hctx.lftLeLeft hα)
        (hshared.endLifetimes hctx.endCtx hend₀ hend')
  | @deadShrBorrow Γ₀ v₀ τ₀ α β τ_b τ_inner
      v_inner hv hτ hα hshared =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      cases v_inner with
      | none =>
          simp only [Value.EndLifetimes] at hendv
          obtain ⟨τ'_b, rfl, hendb⟩ := hendv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hctx.endCtx hendb hend')
      | some v_inner =>
          simp only [Value.EndLifetimes] at hendv
          obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ := hendv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hctx.endCtx hendb hend')
  | deadShrBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ := hendv
      exact .deadShrBorrowSkip rfl (ih hctx hendInner hend)
  | @mutLoan Γ₀ v₀ τ₀ ℓ α₀ α β τ_f τ_view τ_seq
      hv hα hmem hshared =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hendseq⟩ := hendv
      have hall :
          List.Forall₂ (BC.Value.EndLifetimes Alpha)
            (τ_f :: τ_seq) (τ'_f :: τ'_seq) :=
        .cons hendf hendseq
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.Forall₂.exists_of_mem_left hall hmem
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes Alpha
            (.mutLoan (BC.endLifetime Alpha β) τ'_view) := by
        by_cases hβ : BC.LftMem β Alpha
        · simp [BC.Value.EndLifetimes, BC.endLifetime, hβ, hendview]
        · simp [BC.Value.EndLifetimes, BC.endLifetime, hβ, hendview]
      exact .mutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hctx.endCtx hsource hend)
  | @virtualMutLoan Γ₀ v₀ τ₀ α₀ α β v_inner
      τ_f τ_view τ_seq hv hα hmem hshared =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hendseq⟩ := hendv
      have hall :
          List.Forall₂ (BC.Value.EndLifetimes Alpha)
            (τ_f :: τ_seq) (τ'_f :: τ'_seq) :=
        .cons hendf hendseq
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.Forall₂.exists_of_mem_left hall hmem
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes Alpha
            (.mutLoan (BC.endLifetime Alpha β) τ'_view) := by
        by_cases hβ : BC.LftMem β Alpha
        · simp [BC.Value.EndLifetimes, BC.endLifetime, hβ, hendview]
        · simp [BC.Value.EndLifetimes, BC.endLifetime, hβ, hendview]
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hctx.endCtx hsource hend)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα)
        (ih hctx hendInner hend')
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hendseq⟩ := hendv
      exact .virtualMutLoanSkip rfl (ih hctx hendInner hend)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv
      exact .fakeMutLoanSkip rfl (ih hctx hendInner hend)
  | shrLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (hctx.lftLeLeft hα)
        (ih hctx hendInner hend')
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv
      obtain ⟨τ'', rfl, hend'⟩ := hend
      exact .box rfl rfl (ih hctx hendInner hend')
  | @botBot Γ₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      subst τ'
      cases v_inner with
      | none =>
          simp only [Value.EndLifetimes] at hendv
          subst v'
          exact .botBot rfl rfl hcompat
      | some v_inner =>
          simp only [Value.EndLifetimes] at hendv
          obtain ⟨v'_inner, rfl, hendInner⟩ := hendv
          exact .botBot rfl rfl hcompat
  | botEnter hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv
      exact .botEnter rfl (ih hctx hendInner hend)
  | bot hτ hcompat =>
      intro v' τ' hendv hend
      subst hτ
      subst τ'
      exact .bot rfl (hcompat.endValue hendv)
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      simp only [Value.EndLifetimes] at hendv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv
      exact .shrLoanLeft rfl (ih hctx hendInner hend)
  | @mutLoanRight Γ₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .mutLoanRight rfl
        (ih (hctx.kill α) hendv hend')
  | shrLoanDeadRight hτ hdead hinner ih =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (ih hctx hendv hend')
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'_p, τ'_c, rfl, hendp, hendc⟩ :=
        hend.mutBorrow_inv
      exact .mutBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hendv hend)
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'_b, rfl, hendb⟩ := hend.shrBorrow_inv
      exact .shrBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hendv hend)

theorem SharedSubtypeVT.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT Γ v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    SharedSubtypeVT (Γ.killSet Alpha) v' τ' :=
  hty.endLifetimesCtx (SharedEndCtx.ofGroup hgroup) hendv hend

end BorrowCheck.LLBCA
