/-
  Split lifetime validity: visible lifetime occurrences are checked in one
  context, the lifetimes of hidden shared loans in another. Proof-only
  auxiliary predicate, used to run the backward subtyping transport with a
  validity context that only constrains the lifetimes `Value.FrozenLifetimes`
  inspects (doc/Proofs/llbca.typ, § Environments).
-/
module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The context checking a shared loan's lifetime: `Γ` for a visible loan,
    `Γh` for a hidden one. -/
def visCtx (Γ Γh : BC.LftCtx) : Bool → BC.LftCtx
  | true => Γ
  | false => Γh

mutual
/-- `Value.AllValidLifetimes` with the lifetimes of hidden shared loans and the
    sets stored in cyclic values checked in `Γh` instead of `Γ`. -/
def Value.AllValidLifetimesH (Γ Γh : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AllValidLifetimesH Γ Γh
  | .tuple vs => Values.AllValidLifetimesH Γ Γh vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftValid Γ α ∧ τ_p_0.ValidLifetimes Γ ∧
      τ_p.ValidLifetimes Γ ∧ Value.AllValidLifetimesH Γ Γh v_cur
  | .pinnedMutBorrow _ α₀ β τ_p_0 τ_p τ_c v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftValid Γ β ∧ τ_p_0.ValidLifetimes Γ ∧ τ_p.ValidLifetimes Γ ∧
      τ_c.ValidLifetimes Γ ∧ Value.AllValidLifetimesH Γ Γh v_cur
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      BC.LftValid Γ α ∧ τ_p_0.ValidLifetimes Γ ∧ τ_p.ValidLifetimes Γ ∧
      τ_c_0.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      BC.LftValid Γ α ∧ τ_p_0.ValidLifetimes Γ ∧ τ_p.ValidLifetimes Γ ∧
      τ_c_0.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ ∧ Value.AllValidLifetimesH Γ Γh v
  | .virtualMutLoan α₀ α v τ_f τs =>
      BC.LftValid Γ α₀ ∧ BC.LftValid Γ α ∧
      Value.AllValidLifetimesH Γ Γh v ∧
      τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      BC.LftValid Γ α ∧ (∀ γ ∈ Α_c, BC.LftValid Γh γ) ∧
      τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_cur =>
      BC.LftValid Γ β ∧ (∀ γ ∈ Α_c, BC.LftValid Γh γ) ∧ τ_p_0.ValidLifetimes Γ ∧
      τ_p.ValidLifetimes Γ ∧ τ_c_0.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ ∧
      Value.AllValidLifetimesH Γ Γh v_cur
  | .fakeMutLoan α v =>
      BC.LftValid Γ α ∧ Value.AllValidLifetimesH Γ Γh v
  | .shrLoan vis _ α v =>
      BC.LftValid (visCtx Γ Γh vis) α ∧ Value.AllValidLifetimesH Γ Γh v
  | .shrBorrow _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ τ₀.ValidLifetimes Γ ∧
      BC.LftValid Γ α ∧ τ.ValidLifetimes Γ
  | .deadShrBorrow α τ₀ τ none =>
      BC.LftValid Γ α ∧ τ₀.ValidLifetimes Γ ∧ τ.ValidLifetimes Γ
  | .deadShrBorrow α τ₀ τ (some v) =>
      BC.LftValid Γ α ∧ τ₀.ValidLifetimes Γ ∧ τ.ValidLifetimes Γ ∧
      Value.AllValidLifetimesH Γ Γh v
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀ ∧
        BC.LftValid Γ β ∧ τ_p.ValidLifetimes Γ ∧
        τ_f_0.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftValid Γ α ∧ BC.LftValid Γ β ∧ v_b.AllValidLifetimesH Γ Γh ∧
        τ_p.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      BC.LftLive Γ β₀ ∧ BC.LftValid Γ β ∧ (∀ γ ∈ Α_c, BC.LftValid Γh γ) ∧
        τ_f_0.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ ∧
        τ_p.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftValid Γ α ∧
        BC.LftLive Γ β₀ ∧ BC.LftValid Γ β ∧ v_c.AllValidLifetimesH Γ Γh ∧
        τ_p.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ ∧
        ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftValid Γ α ∧ BC.LftValid Γ β ∧ v_l.AllValidLifetimesH Γ Γh ∧
        τ_p.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      BC.LftLive Γ β₀ ∧ BC.LftLive Γ β ∧ (∀ γ ∈ Α_c, BC.LftValid Γh γ) ∧
        v_c.AllValidLifetimesH Γ Γh ∧
        τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .box v => Value.AllValidLifetimesH Γ Γh v
  | .adt _ _ _ none _ vs _ ζ _ => BC.LftValid Γ ζ ∧ Values.AllValidLifetimesH Γ Γh vs
  | .adt _ _ _ (some (αs, θ₀)) τs vs _ ζ _ =>
      (∀ α ∈ αs, BC.LftValid Γ α) ∧
      (∀ τ ∈ τs, τ.ValidLifetimes Γ) ∧ θ₀.ValidLifetimes Γ ∧
      BC.LftValid Γ ζ ∧ Values.AllValidLifetimesH Γ Γh vs
  | .variants T _ τs vs V =>
      Values.AllValidLifetimesH Γ Γh vs ∧ (BC.Ty.variants T τs V).ValidLifetimes Γ
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimesH Γ Γh v
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, τ.ValidLifetimes Γ) ∧ τ_fn.ValidLifetimes Γ ∧ τ_fn_0.ValidLifetimes Γ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.AllValidLifetimesH Γ Γh ∧ τ_i_0.ValidLifetimes Γ ∧ τ.ValidLifetimes Γ

def Values.AllValidLifetimesH (Γ Γh : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      Value.AllValidLifetimesH Γ Γh v ∧ Values.AllValidLifetimesH Γ Γh vs
end

mutual
/-- Split validity from validity of the erased value and raw validity in the
    hidden context. -/
theorem Value.AllValidLifetimesH.of_erase {Γ Γh : BC.LftCtx} :
    ∀ {v : Value}, v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ →
      v.AllValidLifetimes Γh → v.AllValidLifetimesH Γ Γh
  | .lit .., h, _ => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h, g =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimesH.of_erase (v := c) h.2.2.2.2.1 g.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h, _ => h
  | .cyclicResBorrow .., h, g => ⟨h.1, h.2.1, g.2.2.1, h.2.2.2⟩
  | .activatedResLoan _ _ _ _ _ c, h, g | .activatedResBorrow _ _ _ _ c, h, g =>
      ⟨h.1, h.2.1, Value.AllValidLifetimesH.of_erase (v := c) h.2.2.1 g.2.2.1, h.2.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h, g =>
      ⟨h.1, h.2.1, g.2.2.1,
        Value.AllValidLifetimesH.of_erase (v := c) h.2.2.2.1 g.2.2.2.1, h.2.2.2.2⟩
  | .var _ w, h, g => Value.AllValidLifetimesH.of_erase (v := w) h g
  | .tuple vs, h, g => Values.AllValidLifetimesH.of_erase (vs := vs) h g
  | .mutLoan _ _ _ _ _ _, h, _ => h
  | .mutBorrow _ _ _ _ _ c, h, g =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimesH.of_erase (v := c) h.2.2.2.2 g.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, h, g =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimesH.of_erase (v := c) h.2.2.2.2.2 g.2.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h, _ => h
  | .deadMutBorrow _ _ _ _ _ (some w), h, g =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimesH.of_erase (v := w) h.2.2.2.2.2 g.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h, g => ⟨h.1, g.2.1, h.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h, g =>
      ⟨h.1, g.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        Value.AllValidLifetimesH.of_erase (v := w) h.2.2.2.2.2.2 g.2.2.2.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, h, g =>
      ⟨(BC.LftValid_some.mpr h.1), (BC.LftValid_some.mpr h.2.1), Value.AllValidLifetimesH.of_erase (v := w) h.2.2.1 g.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h, g => ⟨h.1, Value.AllValidLifetimesH.of_erase (v := w) h.2 g.2⟩
  | .shrLoan false _ _ w, h, g => ⟨g.1, Value.AllValidLifetimesH.of_erase (v := w) h.2 g.2⟩
  | .shrLoan true _ _ w, h, g => ⟨h.1, Value.AllValidLifetimesH.of_erase (v := w) h.2 g.2⟩
  | .shrBorrow _ _ _ _ _, h, _ => h
  | .deadShrBorrow _ _ _ none, h, _ => h
  | .deadShrBorrow _ _ _ (some w), h, g =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimesH.of_erase (v := w) h.2.2.2 g.2.2.2⟩
  | .box w, h, g => Value.AllValidLifetimesH.of_erase (v := w) h g
  | .adt _ _ _ αs _ vs _ _ _, h, g => by
      cases αs with
      | none => exact ⟨h.1, Values.AllValidLifetimesH.of_erase (vs := vs) h.2 g.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            Values.AllValidLifetimesH.of_erase (vs := vs) h.2.2.2.2 g.2.2.2.2⟩
  | .variants _ _ _ vs _, h, g => ⟨Values.AllValidLifetimesH.of_erase (vs := vs) h.1 g.1, h.2⟩
  | .bot none _, h, _ => h
  | .fnPtr .., h, _ => h
  | .bot (some w) _, h, g => Value.AllValidLifetimesH.of_erase (v := w) h g
  | .ifThenElse _ _ w _ _, h, g =>
      ⟨Value.AllValidLifetimesH.of_erase (v := w) h.1 g.1, h.2⟩

theorem Values.AllValidLifetimesH.of_erase {Γ Γh : BC.LftCtx} :
    ∀ {vs : List Value},
      Values.AllValidLifetimes Γ (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)) →
      Values.AllValidLifetimes Γh vs → Values.AllValidLifetimesH Γ Γh vs
  | [], h, _ => h
  | v :: vs, h, g =>
      ⟨Value.AllValidLifetimesH.of_erase (v := v) h.1 g.1,
        Values.AllValidLifetimesH.of_erase (vs := vs) h.2 g.2⟩
end

mutual
/-- Split validity gives validity of the erased value in the visible context. -/
theorem Value.AllValidLifetimesH.eraseHidden {Γ Γh : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimesH Γ Γh →
      v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ
  | .lit .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimesH.eraseHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h => h
  | .cyclicResBorrow .., h => ⟨h.1, h.2.1, fun _ hγ => by simp at hγ, h.2.2.2⟩
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimesH.eraseHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, fun _ hγ => by simp at hγ,
        Value.AllValidLifetimesH.eraseHidden (v := c) h.2.2.2.1, h.2.2.2.2⟩
  | .var _ w, h => Value.AllValidLifetimesH.eraseHidden (v := w) h
  | .tuple vs, h => Values.AllValidLifetimesH.eraseHidden (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimesH.eraseHidden (v := c) h.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimesH.eraseHidden (v := c) h.2.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimesH.eraseHidden (v := w) h.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => ⟨h.1, fun _ hγ => by simp at hγ, h.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h =>
      ⟨h.1, fun _ hγ => by simp at hγ, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        Value.AllValidLifetimesH.eraseHidden (v := w) h.2.2.2.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨(BC.LftValid_some.mp h.1), (BC.LftValid_some.mp h.2.1), Value.AllValidLifetimesH.eraseHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h => ⟨h.1, Value.AllValidLifetimesH.eraseHidden (v := w) h.2⟩
  | .shrLoan false _ _ w, h => ⟨.inl rfl, Value.AllValidLifetimesH.eraseHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h => ⟨h.1, Value.AllValidLifetimesH.eraseHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimesH.eraseHidden (v := w) h.2.2.2⟩
  | .box w, h => Value.AllValidLifetimesH.eraseHidden (v := w) h
  | .adt _ _ _ αs _ vs _ _ _, h => by
      cases αs with
      | none => exact ⟨h.1, Values.AllValidLifetimesH.eraseHidden (vs := vs) h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            Values.AllValidLifetimesH.eraseHidden (vs := vs) h.2.2.2.2⟩
  | .variants _ _ _ vs _, h => ⟨Values.AllValidLifetimesH.eraseHidden (vs := vs) h.1, h.2⟩
  | .bot none _, h => h
  | .fnPtr .., h => h
  | .bot (some w) _, h => Value.AllValidLifetimesH.eraseHidden (v := w) h
  | .ifThenElse _ _ w _ _, h => ⟨Value.AllValidLifetimesH.eraseHidden (v := w) h.1, h.2⟩

theorem Values.AllValidLifetimesH.eraseHidden {Γ Γh : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimesH Γ Γh vs →
      Values.AllValidLifetimes Γ (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs))
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimesH.eraseHidden (v := v) h.1,
        Values.AllValidLifetimesH.eraseHidden (vs := vs) h.2⟩
end

theorem liveOptH_mono {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    {α : Option Lifetime} (h : BC.LftValid Γ α) : BC.LftValid Γ' α := by
  rcases α with _ | α
  · exact BC.LftValid_none
  · exact BC.LftValid_some.mpr (hlive α (BC.LftValid_some.mp h))

private theorem bcMono {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α) {τ : BC.Ty}
    (h : BC.Ty.ValidLifetimes Γ τ) : BC.Ty.ValidLifetimes Γ' τ :=
  BC.Ty.ValidLifetimes.monoLive hlive h

private theorem bcMonoAll {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α) {τs : List BC.Ty}
    (h : ∀ τ ∈ τs, BC.Ty.ValidLifetimes Γ τ) :
    ∀ τ ∈ τs, BC.Ty.ValidLifetimes Γ' τ :=
  fun τ hτ => bcMono hlive (h τ hτ)

mutual
/-- When the visible context's live set is contained in the hidden one's, split
    validity gives raw validity in the hidden context. -/
theorem Value.AllValidLifetimesH.toValid {Γ Γh : BC.LftCtx}
    (hl : ∀ α, BC.LftLive Γ α → BC.LftLive Γh α) :
    ∀ {v : Value}, v.AllValidLifetimesH Γ Γh → v.AllValidLifetimes Γh
  | .lit .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨hl _ h.1, liveOptH_mono hl h.2.1, hl _ h.2.2.1, liveOptH_mono hl h.2.2.2.1,
        Value.AllValidLifetimesH.toValid hl (v := c) h.2.2.2.2.1,
        bcMono hl h.2.2.2.2.2.1, bcMono hl h.2.2.2.2.2.2.1,
        bcMonoAll hl h.2.2.2.2.2.2.2⟩
  | .resBorrow .., h =>
      ⟨hl _ h.1, hl _ h.2.1, hl _ h.2.2.1, liveOptH_mono hl h.2.2.2.1,
        bcMono hl h.2.2.2.2.1, bcMono hl h.2.2.2.2.2.1, bcMono hl h.2.2.2.2.2.2.1,
        bcMonoAll hl h.2.2.2.2.2.2.2⟩
  | .cyclicResBorrow .., h =>
      ⟨hl _ h.1, liveOptH_mono hl h.2.1, h.2.2.1,
        bcMono hl h.2.2.2.1, bcMono hl h.2.2.2.2.1, bcMono hl h.2.2.2.2.2.1,
        bcMonoAll hl h.2.2.2.2.2.2⟩
  | .activatedResLoan _ _ _ _ _ c, h =>
      ⟨liveOptH_mono hl h.1, liveOptH_mono hl h.2.1,
        Value.AllValidLifetimesH.toValid hl (v := c) h.2.2.1,
        bcMono hl h.2.2.2.1, bcMono hl h.2.2.2.2.1, bcMono hl h.2.2.2.2.2⟩
  | .activatedResBorrow _ _ _ _ c, h =>
      ⟨liveOptH_mono hl h.1, liveOptH_mono hl h.2.1,
        Value.AllValidLifetimesH.toValid hl (v := c) h.2.2.1,
        bcMono hl h.2.2.2.1, bcMono hl h.2.2.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h =>
      ⟨hl _ h.1, hl _ h.2.1, h.2.2.1,
        Value.AllValidLifetimesH.toValid hl (v := c) h.2.2.2.1,
        bcMono hl h.2.2.2.2.1, bcMonoAll hl h.2.2.2.2.2⟩
  | .var _ w, h => Value.AllValidLifetimesH.toValid hl (v := w) h
  | .tuple vs, h => Values.AllValidLifetimesH.toValid hl (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h =>
      ⟨hl _ h.1, hl _ h.2.1, bcMono hl h.2.2.1, bcMonoAll hl h.2.2.2⟩
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨hl _ h.1, liveOptH_mono hl h.2.1, bcMono hl h.2.2.1, bcMono hl h.2.2.2.1,
        Value.AllValidLifetimesH.toValid hl (v := c) h.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, h =>
      ⟨hl _ h.1, liveOptH_mono hl h.2.1, bcMono hl h.2.2.1, bcMono hl h.2.2.2.1,
        bcMono hl h.2.2.2.2.1, Value.AllValidLifetimesH.toValid hl (v := c) h.2.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h =>
      ⟨liveOptH_mono hl h.1, bcMono hl h.2.1, bcMono hl h.2.2.1, bcMono hl h.2.2.2.1,
        bcMono hl h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      ⟨liveOptH_mono hl h.1, bcMono hl h.2.1, bcMono hl h.2.2.1, bcMono hl h.2.2.2.1,
        bcMono hl h.2.2.2.2.1, Value.AllValidLifetimesH.toValid hl (v := w) h.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h =>
      ⟨liveOptH_mono hl h.1, h.2.1,
        bcMono hl h.2.2.1, bcMonoAll hl h.2.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h =>
      ⟨liveOptH_mono hl h.1, h.2.1,
        bcMono hl h.2.2.1, bcMono hl h.2.2.2.1, bcMono hl h.2.2.2.2.1, bcMono hl h.2.2.2.2.2.1,
        Value.AllValidLifetimesH.toValid hl (v := w) h.2.2.2.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨hl _ (BC.LftValid_some.mp h.1), hl _ (BC.LftValid_some.mp h.2.1),
        Value.AllValidLifetimesH.toValid hl (v := w) h.2.2.1,
        bcMono hl h.2.2.2.1, bcMonoAll hl h.2.2.2.2⟩
  | .fakeMutLoan _ w, h =>
      ⟨liveOptH_mono hl h.1, Value.AllValidLifetimesH.toValid hl (v := w) h.2⟩
  | .shrLoan false _ _ w, h => ⟨h.1, Value.AllValidLifetimesH.toValid hl (v := w) h.2⟩
  | .shrLoan true _ _ w, h =>
      ⟨liveOptH_mono hl h.1, Value.AllValidLifetimesH.toValid hl (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h =>
      ⟨hl _ h.1, bcMono hl h.2.1, liveOptH_mono hl h.2.2.1, bcMono hl h.2.2.2⟩
  | .deadShrBorrow _ _ _ none, h => ⟨liveOptH_mono hl h.1, bcMono hl h.2.1, bcMono hl h.2.2⟩
  | .deadShrBorrow _ _ _ (some w), h =>
      ⟨liveOptH_mono hl h.1, bcMono hl h.2.1, bcMono hl h.2.2.1,
        Value.AllValidLifetimesH.toValid hl (v := w) h.2.2.2⟩
  | .box w, h => Value.AllValidLifetimesH.toValid hl (v := w) h
  | .adt _ _ _ αs _ vs _ _ _, h => by
      cases αs with
      | none => exact ⟨liveOptH_mono hl h.1, Values.AllValidLifetimesH.toValid hl (vs := vs) h.2⟩
      | some lfts =>
          exact ⟨fun α hα => liveOptH_mono hl (h.1 α hα), bcMonoAll hl h.2.1,
            bcMono hl h.2.2.1, liveOptH_mono hl h.2.2.2.1,
            Values.AllValidLifetimesH.toValid hl (vs := vs) h.2.2.2.2⟩
  | .variants _ _ _ vs _, h => ⟨Values.AllValidLifetimesH.toValid hl (vs := vs) h.1, bcMono hl h.2⟩
  | .bot none _, h => h
  | .fnPtr .., h => ⟨fun τ hτ => bcMono hl (h.1 τ hτ), bcMono hl h.2.1, bcMono hl h.2.2⟩
  | .bot (some w) _, h => Value.AllValidLifetimesH.toValid hl (v := w) h
  | .ifThenElse _ _ w _ _, h =>
      ⟨Value.AllValidLifetimesH.toValid hl (v := w) h.1, bcMono hl h.2.1, bcMono hl h.2.2⟩

theorem Values.AllValidLifetimesH.toValid {Γ Γh : BC.LftCtx}
    (hl : ∀ α, BC.LftLive Γ α → BC.LftLive Γh α) :
    ∀ {vs : List Value}, Values.AllValidLifetimesH Γ Γh vs → Values.AllValidLifetimes Γh vs
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimesH.toValid hl (v := v) h.1,
        Values.AllValidLifetimesH.toValid hl (vs := vs) h.2⟩
end

/-- Raw validity is split validity with both contexts equal. -/
theorem Value.AllValidLifetimesH.of_valid {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.AllValidLifetimesH Γ Γ :=
  Value.AllValidLifetimesH.of_erase
    (Value.AllValidLifetimes.eraseCyclicSets (Value.AllValidLifetimes.eraseHidden h)) h

theorem Value.AllValidLifetimesH.valid {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimesH Γ Γ) : v.AllValidLifetimes Γ :=
  Value.AllValidLifetimesH.toValid (fun _ h => h) h

theorem Values.AllValidLifetimesH.get {Γ Γh : BC.LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimesH Γ Γh vs) (i : Nat) (hi : i < vs.length) :
    Value.AllValidLifetimesH Γ Γh vs[i] := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.AllValidLifetimesH.append_one {Γ Γh : BC.LftCtx} {vs : List Value} {v : Value}
    (hvs : Values.AllValidLifetimesH Γ Γh vs) (hv : v.AllValidLifetimesH Γ Γh) :
    Values.AllValidLifetimesH Γ Γh (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons w ws ih => exact ⟨hvs.1, ih hvs.2⟩

/-- `toBC_allLive` for split validity: hidden shared loans vanish in `toBC`. -/
theorem toBC_allLiveH {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γh : BC.LftCtx} {v : Value} {τ_v : BC.Ty}
    (hwf : v.WeakWellFormed D Δ)
    (hal : v.AllValidLifetimesH Γ Γh) (h : v.toBC = τ_v) :
    τ_v.ValidLifetimes Γ :=
  toBC_allLive hwf.eraseHidden.eraseCyclicSets hal.eraseHidden
    (((Value.toBC_eraseCyclicSets _).trans (Value.toBC_eraseHidden v)).trans h)

/-- A raw-valid value with frozen lifetimes is split-valid with the frozen
    context for visible occurrences. -/
theorem Value.AllValidLifetimesH.of_frozen {Γ : BC.LftCtx} {v : Value}
    (hv : v.AllValidLifetimes Γ) (hf : v.FrozenLifetimes Γ) :
    v.AllValidLifetimesH Γ.frozenOnly Γ :=
  Value.AllValidLifetimesH.of_erase hf hv

theorem Value.AllValidLifetimesH.frozenLifetimes {Γ Γh : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimesH Γ.frozenOnly Γh) : v.FrozenLifetimes Γ :=
  h.eraseHidden

end BorrowCheck.LLBCA

end
