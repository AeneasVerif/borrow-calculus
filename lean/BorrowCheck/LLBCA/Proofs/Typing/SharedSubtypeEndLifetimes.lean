module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Order/death transport and death of every lifetime selected by the
    target-context normalizer. The checking context may be killed further. -/
structure SharedEndCtx (Γ Γ' Ξ : LftCtx) : Prop where
  endCtx : BC.EndCtx Γ Γ' Ξ
  endedDead : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Γ' α
private theorem SharedEndCtx.ofGroup
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    SharedEndCtx Γ (Γ.kill Alpha) (Γ.kill Alpha) where
  endCtx := BC.EndCtx.of_killSet Γ Alpha
  endedDead := by
    intro α hα
    exact hα

private theorem SharedEndCtx.kill
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ) (α : Option Lifetime) :
    SharedEndCtx (Γ.killOpt α)
      (Γ'.killOpt (BC.LftCtx.endLft Ξ α)) Ξ where
  endCtx := hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    exact (hctx.endedDead hβ).kill_mono _
private theorem SharedEndCtx.lftLeLeft
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' (BC.LftCtx.endLft Ξ α) β := by
  by_cases hβ : BC.LftDead Ξ β
  · have hmapped := hctx.endCtx.lftLe h
    have hdead : BC.LftDead Γ' (BC.LftCtx.endLft Ξ α) := by
      exact BC.LftDead.leDead (.emptyDead rfl) (by
        simpa [BC.LftCtx.endLft, hβ] using hmapped)
    exact BC.LftLe.deadLe hdead
  · simpa [BC.LftCtx.endLft, hβ] using hctx.endCtx.lftLe h
private theorem SharedEndCtx.lftLeRight
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' α (BC.LftCtx.endLft Ξ β) := by
  by_cases hα : BC.LftDead Ξ α
  · exact BC.LftLe.deadLe (hctx.endedDead hα)
  · simpa [BC.LftCtx.endLft, hα] using hctx.endCtx.lftLe h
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

private theorem List.exists_of_mem_left_indexed
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), R xs[i] ys[i])
    {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  subst hget
  exact ⟨ys[i], List.getElem_mem (by grind), h i hi⟩

private theorem ended_view {D : BC.DeclCtx} {Ξ : LftCtx}
    {f f' t : BC.Ty} {ts ts' : List BC.Ty}
    (hf : BC.Ty.EndLifetimes D Ξ f f')
    (hlen : ts.length = ts'.length)
    (hs : ∀ i (hi : i < ts.length), BC.Ty.EndLifetimes D Ξ ts[i] ts'[i])
    (ht : t ∈ f :: ts) :
    ∃ t' ∈ f' :: ts', BC.Ty.EndLifetimes D Ξ t t' := by
  apply List.exists_of_mem_left_indexed (xs := f :: ts) (ys := f' :: ts') (by simp [hlen]) _ ht
  intro i hi
  cases i with
  | zero => exact hf
  | succ i => exact hs i (by simpa using hi)

private theorem mutBorrow_end_normalized {D : BC.DeclCtx} {Ξ : LftCtx}
    {β : Option Lifetime} {p p' c c' : BC.Ty}
    (hp : BC.Ty.EndLifetimes D Ξ p p') (hc : BC.Ty.EndLifetimes D Ξ c c') :
    BC.Ty.EndLifetimes D Ξ (.mutBorrow β p c)
      (.mutBorrow (BC.LftCtx.endLft Ξ β) p' c') := by
  by_cases hd : BC.LftDead Ξ β
  · rw [BC.LftCtx.endLft, if_pos hd]
    exact BC.Ty.EndLifetimes.mutBorrowDead rfl rfl hd hp hc
  · rw [BC.LftCtx.endLft, if_neg hd]
    exact BC.Ty.EndLifetimes.mutBorrowLive rfl rfl (liveNonempty_of_not_dead hd) hp hc

/-- Ending a value keeps it compatible with a type its BC conversion is compatible
    with: both are compatible with the ending of the conversion. -/
private theorem CompatType.endValue {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ : BC.Ty}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Ξ v') :
    CompatType D v' τ := by
  have hwfsrc := hwfv.toBC_layout
  obtain ⟨τ'_v, hbc⟩ := BC.Ty.existsEndLifetimes (Δ := Δ.toBC) hD Ξ v.toBC
    hwfsrc.toWF
  have hsub := hendv.toBCSubtype hD hwfsrc.toL (hwfsrc.closed _) hbc
  have hwfend := (hbc.wellFormedL_iff hD (hwfsrc.closed _)).mp hwfsrc.toL
  have hc₁ := hsub.toCompatRec_target hD hwfend (hbc.closed hD (hwfsrc.closed _))
  have hc₂ : BC.Compat D v.toBC τ'_v := (hbc.wellFormedL_compat hD).2 hwfsrc.toL
  exact hc₁.trans (hc₂.symm.trans hcompat)

/-- Ending a value and a type it is compatible with keeps them compatible. -/
theorem CompatType.endLifetimes {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ τ' : BC.Ty}
    (hcompat : CompatType D v τ)
    (hwfv : v.toBC.WellFormed D Δ.toBC)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') :
    CompatType D v' τ' := by
  obtain ⟨τ'_v, hbc⟩ := BC.Ty.existsEndLifetimes hD Ξ v.toBC hwfv
  have hsub := hendv.toBCSubtype hD hwfv.toL hwfv.closed hbc
  have hwfend := hbc.wf_fwd hD hwfv
  have hc₁ := hsub.toCompatRec_target hD hwfend.toL
  exact hc₁.trans (BC.Compat.endLifetimes hD hcompat hwfv hbc hend)

private theorem Value.EndLifetimes.deadMutBorrow_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c v'?,
      out = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c v'? ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c_0.EndLifetimes D Ξ τ'_c_0 ∧ τ_c.EndLifetimes D Ξ τ'_c := by
  cases h with
  | deadMutBorrowNone hsource hout hp₀ hp hc₀ hc =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, _, rfl, hp₀, hp, hc₀, hc⟩
  | deadMutBorrowSome hsource hout hp₀ hp hc₀ hc _ =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, _, rfl, hp₀, hp, hc₀, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.shrBorrow_inv
    {Ξ : LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ τ : BC.Ty} {α : Option Lifetime}
    {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.shrBorrow ℓ α₀ τ₀ α τ) out) :
    ∃ τ'₀ τ',
      out = .shrBorrow ℓ α₀ τ'₀ α τ' ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | shrBorrow hsource hout h₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, h₀, hb⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.deadShrBorrow_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {v? : Option Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.deadShrBorrow α τ₀ τ v?) out) :
    ∃ τ'₀ τ' v'?, out = .deadShrBorrow α τ'₀ τ' v'? ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | deadShrBorrowNone hsource hout hb₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hb₀, hb⟩
  | deadShrBorrowSome hsource hout hb₀ hb _ =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hb₀, hb⟩
  | _ => simp at *

private theorem Value.EndLifetimes.fakeMutLoan_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Ξ (.fakeMutLoan α v) out) :
    ∃ v', out = .fakeMutLoan α v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | fakeMutLoan hsource hout hv =>
      injection hsource with _ hvalue
      subst hvalue
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutLoan_inv
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {out : Value}
    (h : Value.EndLifetimes D Ξ (.mutLoan vis ℓ α₀ α τ_f τs) out) :
    ∃ τ'_f τs', out = .mutLoan vis ℓ α₀ α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Ty.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | mutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_inv
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) out) :
    ∃ τ'_f τs', out = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Ξ Α_c) α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Ty.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | cyclicMutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_inv
    {Ξ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c v',
      out = .cyclicMutBorrow ℓ (BC.LftSet.validIn Ξ Α_c) β τ'_p_0 τ'_p τ'_c_0 τ'_c v' ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c_0.EndLifetimes D Ξ τ'_c_0 ∧ τ_c.EndLifetimes D Ξ τ'_c ∧
      v.EndLifetimes D Ξ v' := by
  cases h with
  | cyclicMutBorrow hsource hout hp₀ hp hc₀ hc hv =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, _, rfl, hp₀, hp, hc₀, hc, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.virtualMutLoan_inv
    {Ξ : LftCtx} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.virtualMutLoan α₀ α v τ_f τs) out) :
    ∃ v' τ'_f τs',
      out = .virtualMutLoan α₀ α v' τ'_f τs' ∧
      v.EndLifetimes D Ξ v' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Ty.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | virtualMutLoan hsource hout hv hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hv, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.shrLoan_inv
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Ξ (.shrLoan vis ℓ α v) out) :
    ∃ v', out = .shrLoan vis ℓ α v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | shrLoan hsource hout hv =>
      injection hsource
      subst_vars
      refine ⟨_, rfl, ?_⟩
      simpa using hv
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.box_inv
    {Ξ : LftCtx} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.box v) out) :
    ∃ v', out = .box v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | box hsource hout hv =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.botNone_inv
    {Ξ : LftCtx} {τ : BC.Ty} {out : Value}
    (h : Value.EndLifetimes D Ξ (.bot none τ) out) :
    ∃ τ', out = .bot none τ' ∧ BC.Compat D τ τ' := by
  cases h with
  | botNone hsource hout hc =>
      injection hsource with _ hτ
      subst hτ
      subst hout
      exact ⟨_, rfl, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.botSome_inv
    {Ξ : LftCtx} {v : Value} {τ : BC.Ty}
    {out : Value}
    (h : Value.EndLifetimes D Ξ (.bot (some v) τ) out) :
    ∃ v' τ', out = .bot (some v') τ' ∧ v.EndLifetimes D Ξ v' ∧
      BC.Compat D τ τ' := by
  cases h with
  | botSome hsource hout hv hc =>
      injection hsource with hopt hτ
      injection hopt with hvalue
      subst hvalue
      subst hτ
      subst hout
      exact ⟨_, _, rfl, hv, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.deadMutBorrowSome_inv
    {Ξ : LftCtx} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    {out : Value}
    (h : Value.EndLifetimes D Ξ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v)) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c v',
      out = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c (some v') ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | deadMutBorrowSome hsource hout _ _ _ _ hv =>
      injection hsource with hα hp₀ hp hc₀ hc hopt
      injection hopt with hvalue
      subst hvalue hα hp₀ hp hc₀ hc
      subst hout
      exact ⟨_, _, _, _, _, rfl, hv⟩
  | _ => simp at *

private theorem Value.EndLifetimes.deadShrBorrowSome_inv
    {Ξ : LftCtx} {α : Option Lifetime} {τ₀ τ : BC.Ty} {v : Value}
    {out : Value}
    (h : Value.EndLifetimes D Ξ (.deadShrBorrow α τ₀ τ (some v)) out) :
    ∃ τ'₀ τ' v', out = .deadShrBorrow α τ'₀ τ' (some v') ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | deadShrBorrowSome hsource hout _ _ hv =>
      injection hsource with hα h₀ hτ hopt
      injection hopt with hvalue
      subst hvalue hα h₀ hτ
      subst hout
      exact ⟨_, _, _, rfl, hv⟩
  | _ => simp at *

private theorem BC.Ty.EndLifetimes.mutLoan_normalized
    {Ξ : LftCtx} {β : Option Lifetime} {τ τ' : BC.Ty}
    (hend : τ.EndLifetimes D Ξ τ') :
    (BC.Ty.mutLoan β τ).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ β) τ') := by
  by_cases hβ : BC.LftDead Ξ β
  · rw [BC.LftCtx.endLft, if_pos hβ]
    exact BC.Ty.EndLifetimes.mutLoanDead rfl rfl hβ hend
  · rw [BC.LftCtx.endLft, if_neg hβ]
    exact BC.Ty.EndLifetimes.mutLoanLive rfl rfl (liveNonempty_of_not_dead hβ) hend

/-- ADT ending preserves the constructor flag and field structure, and
    transports well-formed annotations by compatibility. -/
private theorem Value.EndLifetimes.adt_inv {Δ : TyVarCtx} {Ξ : LftCtx}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {v' : Value}
    (hD : D.WellFormed) (hargs : ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ)
    (h : Value.EndLifetimes D Ξ (.adt T n cons αs? τs vs ηs ζ φ) v') :
    ∃ αs' ρs vs' ζ', v' = .adt T n cons αs' ρs vs' ηs ζ' φ ∧ ζ' = Ξ.endLft ζ ∧
      ∃ hlenτ : τs.length = ρs.length, ∃ hlenvs : vs.length = vs'.length,
        (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) ∧
        ∀ k (hk : k < vs.length), Value.EndLifetimes D Ξ vs[k] vs'[k] := by
  cases h with
  | adt hsource hout _ _ hlenτ hendsτ _ hlenvs hendsvs hζ =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, rfl, rfl, hlenτ, hlenvs,
        fun j hj => ((hendsτ j hj).wellFormedL_compat hD
          (hargs _ (List.getElem_mem hj)).closed).2 (hargs _ (List.getElem_mem hj)).toL,
        hendsvs⟩
  | cons hsource hout hlenτ hcompτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, rfl, (BC.LftCtx.endLft_none Ξ).symm, hlenτ, hlenvs, hcompτ, hendsvs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.variants_inv {Ξ : LftCtx}
    {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))} {v' : Value}
    (h : Value.EndLifetimes D Ξ (.variants T n τs vs V) v') :
    ∃ ρs vs' V', v' = .variants T n ρs vs' V' ∧
      ∃ hlenτ : τs.length = ρs.length, ∃ hlenvs : vs.length = vs'.length,
        (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) ∧
        (∀ k (hk : k < vs.length), Value.EndLifetimes D Ξ vs[k] vs'[k]) ∧
        BC.Ty.EndLifetimes D Ξ (.variants T τs V) (.variants T ρs V') := by
  cases h with
  | variants hsource hout hlenvs hendsvs hbc =>
      injection hsource
      subst_vars
      obtain ⟨ρs', V'', he, hlenτ, hcomp, -⟩ := BC.Ty.EndLifetimes.variants_inv hbc
      injection he with _ hρ hV
      subst hρ hV
      exact ⟨_, _, _, rfl, hlenτ, hlenvs, fun j hj => hcomp j hj (by omega), hendsvs, hbc⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.symbolic_inv {Ξ : LftCtx} {s : SymbolicId}
    {vis : Bool} {l : Literal} {out : Value}
    (h : (Value.lit (some (s, vis)) l).EndLifetimes D Ξ out) :
    out = .lit (some (s, vis)) l := by
  cases h with
  | lit he ho => cases he; exact ho
  | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrowNone he | deadMutBorrowSome he
  | cyclicMutLoan he | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrowNone he | deadShrBorrowSome he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | ifThenElse he | fnPtr he | variants he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {Ξ : LftCtx} {s : SymbolicId}
    {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty} {out : Value}
    (h : (Value.ifThenElse s b v τ_i_0 τ).EndLifetimes D Ξ out) :
    ∃ v' τ'_i_0 τ', out = .ifThenElse s b v' τ'_i_0 τ' ∧
      v.EndLifetimes D Ξ v' ∧ τ_i_0.EndLifetimes D Ξ τ'_i_0 ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | ifThenElse he ho hv hi ht => cases he; exact ⟨_, _, _, ho, hv, hi, ht⟩
  | lit he | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrowNone he | deadMutBorrowSome he
  | cyclicMutLoan he | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrowNone he | deadShrBorrowSome he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | fnPtr he | variants he => cases he

private theorem bcSymbolicEnd_inv {Ξ : LftCtx} {s : SymbolicId}
    {l : BC.Literal.Ty} {out : BC.Ty}
    (h : (BC.Ty.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | ifThenElse he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he | variants he => cases he

private theorem bcConditionalEnd_inv {Ξ : LftCtx} {s : SymbolicId}
    {τ₀ τ₁ out : BC.Ty} (h : (BC.Ty.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ a b, out = .ifThenElse s a b ∧
      τ₀.EndLifetimes D Ξ a ∧ τ₁.EndLifetimes D Ξ b := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | symbolic he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he | variants he => cases he

/-- The field values of a valid ADT value are valid. -/
private theorem Value.AllValidLifetimes.adt_vs {Γ : BC.LftCtx} {T : String} {n : Nat}
    {b : Bool} {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (h : (Value.adt T n b αs τs vs ηs ζ φ).AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h.2
  | some αs => exact h.2.2.2.2

section SanitizedEnding

variable {Δb : BC.TyVarCtx}

/-- The sanitization of a well-formed value is well formed (it is the value). -/
private theorem wf_sanitize {a : BC.Ty} (ha : a.WellFormed D Δb) :
    (a.sanitize []).WellFormed D Δb := by
  rw [BC.Ty.sanitize_of_LC a [] ha.closed]; exact ha

/-- An ending of the sanitization of a well-formed value is well formed. -/
private theorem endSan_wf (hD : D.WellFormed) {Ξ : LftCtx} {a a' : BC.Ty}
    (ha : a.WellFormed D Δb) (h : (a.sanitize []).EndLifetimes D Ξ a') :
    a'.WellFormed D Δb :=
  h.wf_fwd hD (wf_sanitize ha)

/-- A closed value is its own sanitization. -/
private theorem endSan_of_wf {Ξ : LftCtx} {a a' : BC.Ty} (ha : a.WellFormed D Δb)
    (h : a.EndLifetimes D Ξ a') : (a.sanitize []).EndLifetimes D Ξ a' := by
  rw [BC.Ty.sanitize_of_LC a [] ha.closed]; exact h

/-- Shared subtyping from a value closed outside its layout annotations to an
    ending of a sanitized target. -/
private theorem shrEndLS (hD : D.WellFormed) {Γ Γ' Ξ : LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {a b a' b' : BC.Ty} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormed D Δb)
    (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    BC.SharedSubtype D Δb Γ' a' b' :=
  h.endLifetimesSan hD hctx ha.toL (endSan_of_wf ha h₀) h₁

/-- Shared subtyping from an ending of a sanitized source to a value closed
    outside its layout annotations. -/
private theorem shrEndSL (hD : D.WellFormed) {Γ Γ' Ξ : LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {a b a' b' : BC.Ty} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormed D Δb)
    (h₀ : (a.sanitize []).EndLifetimes D Ξ a') (h₁ : b.EndLifetimes D Ξ b') :
    BC.SharedSubtype D Δb Γ' a' b' :=
  h.endLifetimesSan hD hctx ha.toL h₀ (endSan_of_wf (h.wf_fwd hD ha) h₁)

/-- Compatibility with a sanitized type. -/
private theorem compat_s0 (hD : D.WellFormed) {a b : BC.Ty} (h : BC.Compat D a b)
    (ha : a.WellFormed D Δb) : BC.Compat D a (b.sanitize []) := by
  rw [BC.Ty.sanitize_of_LC b [] ((h.closed_iff hD).mp ha.closed)]
  exact h

/-- `shrEndLS` for a source that is only a well-formed layout. -/
private theorem shrEndLSLayout (hD : D.WellFormed) {Γ Γ' Ξ : LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {a b a' b' : BC.Ty} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedLayout D Δb)
    (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    BC.SharedSubtype D Δb Γ' a' b' := by
  have hca : a.Closed := ha.closed _
  refine h.endLifetimesSan hD hctx ha.toL ?_ h₁
  rw [BC.Ty.sanitize_of_LC a [] (ha.closed _)]; exact h₀

/-- `compat_s0` for a source that is only a well-formed layout. -/
private theorem compat_s0Layout (hD : D.WellFormed) {a b : BC.Ty} (h : BC.Compat D a b)
    (ha : a.WellFormedLayout D Δb) : BC.Compat D a (b.sanitize []) := by
  rw [BC.Ty.sanitize_of_LC b [] ((h.closed_iff hD).mp (ha.closed _))]
  exact h

end SanitizedEnding

/-- An element of a sanitized list. -/
private theorem getElem_map_san {xs : List BC.Ty} {i : Nat}
    (hi : i < (xs.map (BC.Ty.sanitize [])).length) :
    (xs.map (BC.Ty.sanitize []))[i] = (xs[i]'(by simpa using hi)).sanitize [] :=
  List.getElem_map ..

/-- An ending of an element of a list, read in an equal list. -/
private theorem end_getElem_eq {Ξ : LftCtx} {L L' : List BC.Ty} (hL : L = L') {k : Nat}
    (hk : k < L.length) {y : BC.Ty} (h : BC.Ty.EndLifetimes D Ξ (L'[k]'(hL ▸ hk)) y) :
    BC.Ty.EndLifetimes D Ξ L[k] y := by
  subst hL
  exact h

/-- The ending of an element of a sanitized list. -/
private theorem endLifetimes_map_getElem {Ξ : LftCtx} {xs : List BC.Ty} {y : BC.Ty}
    {i : Nat} (hi : i < (xs.map (BC.Ty.sanitize [])).length)
    (h : BC.Ty.EndLifetimes D Ξ (xs.map (BC.Ty.sanitize []))[i] y) :
    BC.Ty.EndLifetimes D Ξ ((xs[i]'(by simpa using hi)).sanitize []) y := by
  rwa [List.getElem_map] at h

/-- The normalized ending of a sanitized mutable loan. -/
private theorem mutLoan_sanEnd {Ξ : LftCtx} {β : Option Lifetime} {τ τ' : BC.Ty}
    (h : (τ.sanitize []).EndLifetimes D Ξ τ') :
    ((BC.Ty.mutLoan β τ).sanitize []).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ β) τ') := by
  simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
  exact BC.Ty.EndLifetimes.mutLoan_normalized h

/-- The normalized ending of a sanitized mutable borrow. -/
private theorem mutBorrow_sanEnd {Ξ : LftCtx} {β : Option Lifetime} {p p' c c' : BC.Ty}
    (hp : (p.sanitize []).EndLifetimes D Ξ p') (hc : (c.sanitize []).EndLifetimes D Ξ c') :
    ((BC.Ty.mutBorrow β p c).sanitize []).EndLifetimes D Ξ
      (.mutBorrow (BC.LftCtx.endLft Ξ β) p' c') := by
  simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
  exact mutBorrow_end_normalized hp hc

/-- The ending of a sanitized literal type. -/
private theorem litSanEnd {Ξ : LftCtx} (l : BC.Literal.Ty) :
    ((BC.Ty.lit l).sanitize []).EndLifetimes D Ξ (.lit l) := by
  simp only [BC.Ty.sanitize]
  exact .lit rfl rfl

set_option hygiene false in
/-- The weak well-formedness of a component, read from the unfolded `hwwv`. -/
local macro "ww_close" : tactic => `(tactic| first
  | assumption
  | exact trivial
  | exact hwwv
  | (simp only [Value.WeakWellFormed] at hwwv; exact hwwv)
  | (simp only [Value.WeakWellFormed] at hwwv; exact hwwv.1)
  | (simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2)
  | (simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.1)
  | (simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.2.1)
  | (simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.2.2.1))

/-- `SharedSubtypeVT.endLifetimesCtxRec` towards the sanitized target: the
    observed BC type is ended through its sanitized form, so that the BC types
    the rules existentially choose (lifetimes of the views, promises and
    currents of reserved loans) need not be closed: every BC premise is
    transported between sanitized endpoints (`BC.SharedSubtype.endLifetimesSan`),
    the components of the value being closed by its validity. -/
private theorem Values.mem_hidden_getElem {η : Lifetime} :
    ∀ {vs : List Value} {k : Nat} (hk : k < vs.length), η ∈ vs[k].hidden →
      η ∈ Values.hidden vs
  | v :: vs, 0, _, h => by
      simp only [Values.hidden, List.mem_append]
      exact Or.inl h
  | v :: vs, k + 1, hk, h => by
      simp only [Values.hidden, List.mem_append]
      exact Or.inr (Values.mem_hidden_getElem (by simpa using hk) h)

set_option hygiene false in
/-- The liveness of the hidden lifetimes of a component, read from `hhid`. -/
local macro "hid_close" : tactic => `(tactic| first
  | assumption
  | (intro η hη; simp [Value.hidden] at hη)
  | (intro η hη
     exact hhid η (by
       simp only [Value.hidden, List.mem_append]
       first
       | exact hη
       | exact Or.inl hη
       | exact Or.inr hη)))

/-- Every folded value read in `v` that carries a fold anchor also has hidden lifetimes: the
    conjunct `ζ^? ≠ ∅ ⇒ η⃗ ≠ []` of `W` (`doc/Proofs/llbca.typ`, § Self-referential values,
    *Well-formed ADT values*) at every position of `v`, bottom contents included. -/
def Value.FoldsHidden (v : Value) : Prop :=
  ∀ P T n αs τs υs ηs ζ φ, Read v P (.adt T n false αs τs υs ηs ζ φ) → ζ ≠ none → ηs ≠ []

theorem Value.FoldsHidden.child {v c : Value} {e : PathElem} (h : v.FoldsHidden)
    (hc : v.childAt e = some c) : c.FoldsHidden :=
  fun P T n αs τs υs ηs ζ φ hr => h (e :: P) T n αs τs υs ηs ζ φ (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.FoldsHidden.lit (q : Option (SymbolicId × Bool)) (l : Literal) :
    (Value.lit q l).FoldsHidden := by
  intro P T n αs τs υs ηs ζ φ hr
  cases P with
  | nil => exact absurd (Read.det hr (.base rfl rfl)) (by simp)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      simp [Value.childAt] at hc

theorem Value.WellFormed.foldsHidden {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) : v.FoldsHidden := by
  intro P T n αs τs υs ηs ζ φ hr hζ
  obtain ⟨Α', hw⟩ := hwf.read hr
  obtain ⟨T_d, -, -, -, -, -, -, hnc, -⟩ := hw
  exact (hnc rfl).2.2 hζ

set_option hygiene false in
/-- `Value.FoldsHidden` of a component, read from `hfh`. -/
local macro "fh_close" : tactic => `(tactic| first
  | assumption
  | exact Value.FoldsHidden.lit _ _
  | exact hfh.child (e := .deref) rfl
  | exact hfh.child (e := .loan) rfl
  | exact hfh.child (e := .cycle) rfl
  | exact hfh.child (e := .bot) rfl
  | exact hfh.child (e := .var) rfl
  | exact hfh.child (e := .ifThenElse) rfl)

private theorem SharedSubtypeVT.endLifetimesSan {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {v v' : Value} {τ τ' : BC.Ty}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hhid : ∀ η ∈ v.hidden, BC.LftLive Ξ η) (hfh : v.FoldsHidden)
    (hwfτ : BC.Ty.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : (τ.sanitize []).EndLifetimes D Ξ τ') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVT D Δ Γ' v' τ' := by
  revert hwfτ hvv
  revert v' τ'
  induction hty generalizing Γ' with
  | lit hv hτ hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      cases hendv with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases hend with
        | lit hsource hout =>
          injection hsource
          subst_vars
          exact .lit rfl rfl
            (hs.endLifetimesRec hD hctx.endCtx (by simp) (.lit rfl rfl) (.lit rfl rfl))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | symbolicElim hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Ty.sanitize] at hend
      rw [hendv.symbolic_inv, hend.lit_inv]
      exact .symbolicElim rfl rfl
        (ih hctx trivial (by ww_close) (by hid_close) (by fh_close) (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | symbolicSubtype hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Ty.sanitize] at hend
      rw [hendv.symbolic_inv, bcSymbolicEnd_inv hend]
      exact .symbolicSubtype rfl rfl
        (ih hctx trivial (by ww_close) (by hid_close) (by fh_close) (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | ifThenElseTrue hv hτ hs hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Ty.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Ty.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseTrue rfl rfl
        (ih hctx hwfv.1 (by ww_close) (by hid_close) (by fh_close) hw hea hwt.2.1 hvv.1)
        (shrEndLS hD hctx.endCtx hi hwfv.2.2.2 hpin heb)
  | ifThenElseFalse hv hτ hi hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Ty.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Ty.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseFalse rfl rfl
        (shrEndLS hD hctx.endCtx hi hwfv.2.2.2 hpin hea)
        (ih hctx hwfv.1 (by ww_close) (by hid_close) (by fh_close) hw heb hwt.2.2 hvv.1)
  | var hv hτ hcontains =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      cases hendv with
      | var hsource hout hinner =>
        injection hsource
        subst_vars
        cases hend with
        | var hsourceBC houtBC =>
          injection hsourceBC
          subst_vars
          exact .var rfl rfl hcontains
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | tuple hv hτ hlenType htypes ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      cases hendv with
      | tuple hsource hout hlenV hendsV =>
        injection hsource
        subst_vars
        cases hend with
        | tuple hsource hout hlenT hendsT =>
          injection hsource
          subst_vars
          simp only [List.length_map] at hlenT
          exact .tuple rfl rfl
            (hlenV.symm.trans (hlenType.trans hlenT))
            (fun i hi =>
              ih i (by grind) hctx
                (Values.BCWellFormed.get hwfv i (by grind))
                (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv)
                  (List.getElem?_eq_getElem (by grind)))
                (fun η hη => hhid η (by
                  simp only [Value.hidden]; exact Values.mem_hidden_getElem _ hη))
                (hfh.child (e := .field i) (List.getElem?_eq_getElem (by grind)))
                (hendsV i (by grind))
                (endLifetimes_map_getElem _ (hendsT i (by simp only [List.length_map]; grind)))
                (BC.Ty.WellFormed.tuple_iff.mp hwfτ _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      cases hendv with
      | mutBorrow hsource hout hendp₀ _ hendc =>
        injection hsource
        subst_vars
        obtain ⟨τ'''_p, τ'_c, houtT, hendp', hendc'⟩ :=
          hend.mutBorrow_inv
        have hle := hctx.lftLeLeft hα'
        rw [houtT]
        exact .mutBorrow rfl rfl hle
          (shrEndSL hD hctx.endCtx hpromise
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
          (ih hctx hwfv.2.2 (by ww_close) (by hid_close) (by fh_close) hendc hendc'
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ).2.2.1 hvv.2.2.2.2)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, v'?, rfl, hendp₀, hendp, hendc₀, hendc⟩ :=
        hendv.deadMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadMutBorrow rfl rfl hle
        (shrEndSL hD hctx.endCtx hpromise
          (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
        (shrEndLS hD hctx.endCtx hcurrent hwfv.deadMutBorrow_base.2.2.2 hendc₀ hendc')
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'''_p, τ'''_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, v'_c, rfl, hendp₀, hendp, hendc₀, hendc,
        hendInner⟩ := hendv.cyclicMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .cyclicMutBorrow rfl rfl hle
        (shrEndSL hD hctx.endCtx hpromise
          (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
        (shrEndLS hD hctx.endCtx hcurrent hwfv.2.2.2.2 hendc₀ hendc')
  | pinnedMutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      cases hendv with
      | pinnedMutBorrow hsource hout hendp₀ _ _ hendc =>
        injection hsource
        subst_vars
        obtain ⟨τ'''_p, τ'_c, houtT, hendp', hendc'⟩ :=
          hend.mutBorrow_inv
        have hle := hctx.lftLeLeft hα'
        rw [houtT]
        exact .pinnedMutBorrow rfl rfl hle
          (shrEndSL hD hctx.endCtx hpromise
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
          (ih hctx hwfv.2.2.2 (by ww_close) (by hid_close) (by fh_close) hendc hendc'
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ).2.2.1 hvv.2.2.2.2.2)
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.shrBorrow_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .shrBorrow rfl rfl hle
        (shrEndLS hD hctx.endCtx hshared hwfv.1 hend₀ hend')
  | deadShrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      obtain ⟨τ'₀, τ'_b, v'?, rfl, hend₀, hendb⟩ :=
        hendv.deadShrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadShrBorrow rfl rfl hle
        (shrEndLS hD hctx.endCtx hshared hwfv.deadShrBorrow_base.2 hend₀ hend')
  | fnPtr hv hτ' hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ'
      have hendS := hend
      simp only [BC.Ty.sanitize] at hend
      cases hendv with
      | fnPtr hv ho hτs hτ hτf hτ₀ =>
          cases hv
          subst ho
          obtain rfl := list_eq_map_of_getElem hτs hτ
          obtain ⟨τe, τo, w, rfl, -⟩ := hend.fnPtr_inv
          simp only [Value.WeakWellFormed] at hwwv
          obtain ⟨-, -, _, -, -, -, -, hwfn⟩ := hwwv
          exact .fnPtr rfl rfl (shrEndLS hD hctx.endCtx hs hwfn hτ₀ hendS)
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv ha hb hp hcurrent hmem hshared ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have ha' := ha
      have hb' := hb
      have hwres := hshared.wf_bwd hD hwfτ
      have hwview := BC.Ty.WellFormed.resLoan_iff.mp hwres
      cases hendv with
      | resLoan hv ho hep hec hef hlen hes =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          obtain ⟨p', hep'⟩ := BC.Ty.existsEndLifetimes hD Ξ _ (wf_sanitize hwview.2.2.1)
          obtain ⟨c', hec'⟩ := BC.Ty.existsEndLifetimes hD Ξ _ (wf_sanitize hwview.2.2.2.1)
          have hsrc := endSan_of_wf hwview.2.2.2.2.1 heview
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres.toL
            (by
              simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Ty.EndLifetimes.resLoan rfl rfl rfl rfl hep' hec' hsrc) hend
          exact .resLoan rfl (hctx.lftLeLeft ha') (hctx.lftLeRight hb')
            ((compat_s0 hD hp hwfv.2.2.2.2.1).endLifetimesRec hD hwfv.2.2.2.2.1.toL hep hep')
            (ih hctx hwfv.2.1 (by ww_close) (by hid_close) (by fh_close) hec hec' hwview.2.2.2.1 hvv.2.2.2.2.1)
            hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resBorrow hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
          | variants hv => cases hv
  | resBorrow hv ha hb hmem hf hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have ha' := ha
      have hb' := hb
      cases hendv with
      | resBorrow hv ho hep hlen hes hef₀ _ =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          have hwres := hshared.wf_bwd hD hwfτ
          have hwview := BC.Ty.WellFormed.resBorrow_iff.mp hwres
          obtain ⟨f', hef'⟩ := BC.Ty.existsEndLifetimes hD Ξ _ (wf_sanitize hwview.2.2.1)
          have hsrc := endSan_of_wf hwview.2.1 heview
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres.toL
            (by
              simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Ty.EndLifetimes.resBorrow rfl rfl rfl rfl hsrc hef') hend
          exact .resBorrow rfl (hctx.lftLeRight ha') (hctx.lftLeLeft hb') hmem'
            (shrEndSL hD hctx.endCtx hf hwview.2.2.1 hef' hef₀) hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
          | variants hv => cases hv
  | cyclicResLoan hv hb hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hb' := hb
      cases hendv with
      | cyclicResLoan hv ho hef hlen hes hec =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          have hwres := hshared.wf_bwd hD hwfτ
          have hsrc := endSan_of_wf (BC.Ty.WellFormed.mutLoan_iff.mp hwres).1 heview
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres.toL
            (by
              simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Ty.EndLifetimes.mutLoan_normalized hsrc) hend
          exact .cyclicResLoan rfl (hctx.lftLeRight hb') hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
          | variants hv => cases hv
  | cyclicResBorrow hv hτ hb hmem hf hcurrent =>
      rename_i Γ₀ v₀ τ₀ f fview p cview view ts ℓ Α_c β₀ β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hb' := hb
      obtain ⟨f', c', ho, hef', hec'⟩ := hend.mutBorrow_inv
      rw [ho]
      cases hendv with
      | cyclicResBorrow hv hov hep hlen hes hef₀ _ =>
          cases hv
          subst hov
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          have hwview : BC.Ty.WellFormed D Δ.toBC view := by
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact hwfv.2.2.1
            · exact hwfv.2.2.2 _ hm
          exact .cyclicResBorrow rfl rfl (hctx.lftLeLeft hb') hmem'
            (shrEndSL hD hctx.endCtx hf
              (BC.Ty.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hef' hef₀)
            (shrEndLS hD hctx.endCtx hcurrent hwview heview hec')
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
          | variants hv => cases hv
  | activatedResLoan hv hτ hd hp hc hi ih =>
      rename_i Γ₀ v₀ l τ₀ p pview c cview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      cases hend with
      | resLoan hsource hout hα hβ hep' hec' hef' =>
          injection hsource
          subst_free
          cases hendv with
          | activatedResLoan hv ho hep hec hef hel =>
              cases hv
              subst ho
              have hsourceWF := hwfv.1
              simp only [Value.toBC, BC.Ty.WellFormedLayout.resLoan_iff] at hsourceWF
              have htargetWF := hwfτ
              rw [BC.Ty.WellFormed.resLoan_iff] at htargetWF
              have hi' := ih hctx hwfv.2 (by ww_close) (by hid_close) (by fh_close) hel (mutLoan_sanEnd hef')
                (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨htargetWF.2.2.2.2.1, htargetWF.2.2.2.2.2.2⟩) hvv.2.2.1
              have hd' : BC.LftDead Γ' _ := hctx.endCtx.lftDead hd
              exact .activatedResLoan rfl rfl hd'
                ((compat_s0Layout hD hp hsourceWF.2.2.1).endLifetimesRec hD hsourceWF.2.2.1.toL
                  hep hep')
                (shrEndLSLayout hD hctx.endCtx hc hsourceWF.2.2.2.1 hec hec') hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
          | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
              | variants hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resBorrow hv | box hv | adt hv | cons hv | bot hv
          | fnPtr hv | variants hv => cases hv
  | activatedResBorrow hv hτ hi ih =>
      rename_i Γ₀ v₀ b τ₀ p pview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      cases hend with
      | resBorrow hsource hout hα hβ hep' hef' =>
          injection hsource
          subst_free
          cases hendv with
          | activatedResBorrow hv ho hep hef heb =>
              cases hv
              subst ho
              have hwft := hwfτ
              rw [BC.Ty.WellFormed.resBorrow_iff] at hwft
              have hi' := ih hctx hwfv.2 (by ww_close) (by hid_close) (by fh_close) heb (mutBorrow_sanEnd hef' hep')
                (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hwft.1.symm, hwft.2.2.1, hwft.2.1, hwft.2.2.2.2⟩)
                hvv.2.2.1
              exact .activatedResBorrow rfl rfl hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
          | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
              | variants hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv
          | variants hv => cases hv
  | activatedResLoanSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResLoan hv ho hep hec hef hel =>
          cases hv
          subst ho
          exact .activatedResLoanSkip rfl (ih hctx hwfv.2 (by ww_close) (by hid_close) (by fh_close) hel hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
          | variants hv => cases hv
  | activatedResBorrowSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResBorrow hv ho hep hef heb =>
          cases hv
          subst ho
          exact .activatedResBorrowSkip rfl (ih hctx hwfv.2 (by ww_close) (by hid_close) (by fh_close) heb hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv | deadMutBorrowSome hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv
          | variants hv => cases hv
  | @mutLoan Γ₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
      hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hα' := hα
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.mutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Ty.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Ty.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Ty.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .mutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Ty.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | @cyclicMutLoan Γ₀ v₀ τ₀ vis ℓ Α_c α β τ_f τ_view τ_seq
      hv hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.cyclicMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Ty.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Ty.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Ty.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .cyclicMutLoan rfl hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Ty.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | @virtualMutLoan Γ₀ v₀ τ₀ α₀ α β v_inner
      τ_f τ_view τ_seq hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hα' := hα
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Ty.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.2.1
        · exact hwfv.2.2 _ hmem'
      have hsource :
          ((BC.Ty.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Ty.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Ty.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα')
        (ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendInner hend'
          (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ).1 hvv.2)
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      exact .virtualMutLoanSkip rfl (ih hctx hwfv.1 (by ww_close) (by hid_close) (by fh_close) hendInner hend hwfτ hvv.2.2.1)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      exact .fakeMutLoanSkip rfl (ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendInner hend hwfτ hvv.2)
  | shrLoan hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendInner hend'
          (BC.Ty.WellFormed.shrLoan_iff.mp hwfτ).1 hvv.2)
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.box_inv
      cases hend with
      | box hsource hout hend' =>
        injection hsource
        subst_vars
        exact .box rfl rfl (ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendInner hend'
          (BC.Ty.WellFormed.box_iff.mp hwfτ) hvv)
      | _ => simp only [reduceCtorEq] at *
  | @botBot Γ₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        rw [BC.Ty.sanitize_of_LC _ [] (BC.Ty.WellFormed.bot_iff.mp hwfτ).closed] at hcb
        /- The stored annotation is well formed, and both `End-Bottom` and the
           rule's own `Compat` premise transport that along. -/
        cases v_inner with
        | none =>
            obtain ⟨τ'_s, rfl, hcs⟩ := hendv.botNone_inv
            exact .botBot rfl rfl (hcs.symm.trans (hcompat.trans hcb))
        | some v_inner =>
            obtain ⟨v'_inner, τ'_s, rfl, hendInner, hcs⟩ := hendv.botSome_inv
            exact .botBot rfl rfl (hcs.symm.trans (hcompat.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  | botEnter hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, _, rfl, hendInner, _⟩ := hendv.botSome_inv
      exact .botEnter rfl (ih hctx hwfv.2 (by ww_close) (by hid_close) (by fh_close) hendInner hend hwfτ hvv)
  | deadMutBorrowEnter hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨_, _, _, _, v'_inner, rfl, hendInner⟩ := hendv.deadMutBorrowSome_inv
      exact .deadMutBorrowEnter rfl (ih hctx hwfv.2.2.2.2
        (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.2.2.2.2.2.2.2)
        (by hid_close) (by fh_close) hendInner hend hwfτ hvv.2.2.2.2.2)
  | deadShrBorrowEnter hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨_, _, v'_inner, rfl, hendInner⟩ := hendv.deadShrBorrowSome_inv
      exact .deadShrBorrowEnter rfl (ih hctx hwfv.2.2
        (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.2.2.2)
        (by hid_close) (by fh_close) hendInner hend hwfτ hvv.2.2.2)
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      rw [BC.Ty.sanitize_of_LC _ [] hwfτ.closed] at hend
      have hc := CompatType.endLifetimes hD hcompat hwfv.toBC_layout.toWF hendv hend
      obtain ⟨τ'_p, τ'_c, rfl, -, -⟩ := hend.mutBorrow_inv
      exact .mutBorrowDeadRight rfl (hctx.endCtx.lftDead hdead) hc
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      rw [BC.Ty.sanitize_of_LC _ [] hwfτ.closed] at hend
      have hc := CompatType.endLifetimes hD hcompat hwfv.toBC_layout.toWF hendv hend
      obtain ⟨τ'_b, rfl, -⟩ := hend.shrBorrow_inv
      exact .shrBorrowDeadRight rfl (hctx.endCtx.lftDead hdead) hc
  | bot hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        rw [BC.Ty.sanitize_of_LC _ [] (BC.Ty.WellFormed.bot_iff.mp hwfτ).closed] at hcb
        /- `End-Bottom` relates the stored annotations by `Compat` rather than
           by `EndLifetimes`, so we end the value and then compose with `hcb`. -/
        have hc := hcompat.endValue hD hwfv hendv
        exact .bot rfl (BC.Compat.trans hc hcb)
      | _ => simp only [reduceCtorEq] at *
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      exact .shrLoanLeft rfl (ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendInner hend hwfτ hvv.2)
  | @mutLoanRight Γ₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      have hk := hctx.kill α
      have hi := ih hk hwfv (by ww_close) (by hid_close) (by fh_close) hendv hend'
        (BC.Ty.WellFormed.mutLoan_iff.mp hwfτ).1 hvv
      exact .mutLoanRight rfl hi
  | shrLoanRight hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanRight rfl
        (ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendv hend'
          (BC.Ty.WellFormed.shrLoan_iff.mp hwfτ).1 hvv)
  | resLoanDeadRight hτ hd hpc hcf hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      rw [BC.Ty.WellFormed.resLoan_iff] at hwfτ
      cases hend with
      | resLoan hsource hout hα hβ hep hec hef =>
          injection hsource
          subst_free
          have hi' := ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendv (mutLoan_sanEnd hef)
            (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwfτ.2.2.2.2.1, hwfτ.2.2.2.2.2.2⟩) hvv
          have hd' := hctx.endCtx.lftDead hd
          exact .resLoanDeadRight rfl hd'
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hpc)
              (BC.Ty.WellFormedL.sanitize hD _ hwfτ.2.2.1.toL) hep hec
              (BC.Ty.closedIn_sanitize _ []))
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hcf)
              (BC.Ty.WellFormedL.sanitize hD _ hwfτ.2.2.2.1.toL) hec hef
              (BC.Ty.closedIn_sanitize _ [])) hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resBorrow hs | box hs | bot hs | fnPtr hs | variants hs => cases hs
  | resBorrowRight hτ hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Ty.sanitize, BC.LftVar.sanitize_bind_free] at hend
      rw [BC.Ty.WellFormed.resBorrow_iff] at hwfτ
      cases hend with
      | resBorrow hsource hout hα hβ hep hef =>
          injection hsource
          subst_free
          have hi' := ih hctx hwfv (by ww_close) (by hid_close) (by fh_close) hendv (mutBorrow_sanEnd hef hep)
            (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hwfτ.1.symm, hwfτ.2.2.1, hwfτ.2.1, hwfτ.2.2.2.2⟩) hvv
          exact .resBorrowRight rfl hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resLoan hs | box hs | bot hs | fnPtr hs | variants hs => cases hs
  | adt hv hτ hd hlenα hlenτV hcompat hm hex hσ hlen hfields ih =>
      rename_i Γ₀ v₀ τ₀ T T_d n cons αs? τs αs' τs' σ vs φ
      subst hσ
      simp only [BC.TypeDecl.subst_field_getElem] at hfields ih
      rw [← BC.TypeDecl.length_fieldTypes (αs := αs') (τs := τs')] at hlen
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      have hwfS : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt)
          (τs'.map (BC.Ty.sanitize []))).WellFormedL D Δ.toBC := by
        have h := BC.Ty.WellFormedL.sanitize hD _ hwfτ.toL
        simpa only [BC.Ty.sanitize, BC.LftVar.map_sanitize_ofOpt] using h
      simp only [BC.Ty.sanitize, BC.LftVar.map_sanitize_ofOpt] at hend
      obtain ⟨αs'', ρs, vs', ζ', rfl, hζ', hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      rw [BC.LftCtx.endLft_none] at hζ'
      subst hζ'
      cases hend with
      | adt hsourceBC houtBC hlenαBC hαsBC hlenBC hendsBC =>
          injection hsourceBC with hT hαs hτs
          rw [BC.LftVar.map_ofOpt_inj] at hαs
          subst hαs
          subst_vars
          obtain rfl := BC.endLftArgs_of_pointwise hlenαBC hαsBC
          /- Ending lifetimes on the *target* field types requires a `SubstWfOk`,
             hence the well-formedness of the sanitized BC target, supplied by
             the theorem's `hwfτ` hypothesis. -/
          have hwfTgt' :=
            ((BC.Ty.EndLifetimes.adt rfl rfl hlenαBC hαsBC hlenBC hendsBC).wellFormedL_compat
              hD (by
                refine ⟨fun α hα => ?_, BC.Tys.LC_iff.mpr fun w hw => ?_⟩
                · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
                  exact BC.LftVar.LC_ofOpt [] a
                · obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
                  exact BC.Ty.closedIn_sanitize w₀ []) (Δ := Δ.toBC)).1.mp hwfS
          obtain ⟨⟨T_d₀, hd₀, _, hlenTT⟩, hwfτsT⟩ := BC.Ty.WellFormedL.adt_iff.mp hwfS
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, _, hlenTT'⟩, hwfτs'T⟩ := BC.Ty.WellFormedL.adt_iff.mp hwfTgt'
          obtain rfl := hd.unique hd₁
          have hwfτs := (BC.Ty.WellFormed.adt_iff.mp hwfτ).2.1
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hsf := BC.TypeDecl.sanitize_fieldTypes hD hd n αs' τs'
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC) (n := n)
              (αs := αs')
              (hD.wellFormedCtors hd)
              ⟨hD, hlenTT, hlenTT', hwfτsT, hwfτs'T,
                by
                  refine List.ext_getElem (by simpa using hlenBC) ?_
                  intro j hj hj'
                  simp only [List.length_map] at hj hj'
                  have h := (hendsBC j (by simpa using hj)).shape.symm
                  rw [getElem_map_san] at h
                  simpa only [List.getElem_map] using h,
                fun w hw => by
                  obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
                  exact BC.Ty.closedIn_sanitize w₀ [],
                fun w hw => by
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
                  have hj' : j < (τs'.map (BC.Ty.sanitize [])).length := by omega
                  refine BC.Ty.EndLifetimes.closed hD (hendsBC j hj') ?_
                  rw [getElem_map_san]
                  exact BC.Ty.closedIn_sanitize _ []⟩
              (BC.AnnOk.of_ends hD hlenTT hlenBC
                (fun j hj => by
                  have hj' : j < τs'.length := by simpa using hj
                  have hw := hwfτs _ (List.getElem_mem hj')
                  rw [getElem_map_san, BC.Ty.sanitize_of_LC _ [] hw.closed]
                  exact hw)
                hendsBC)
              hlenBC hendsBC rfl
          refine .adtOld rfl rfl hd (by simpa [BC.endLftArgs] using hlenα)
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => ?_)
            hm hex rfl ?_ ?_
          · have hc := ((hendsBC j (by simp only [List.length_map]; omega)).wellFormedL_compat
              hD (by rw [getElem_map_san]; exact BC.Ty.closedIn_sanitize _ []) |>.2
                (hwfτsT _ (List.getElem_mem _)))
            rw [getElem_map_san] at hc
            exact (hcompτ j (by omega)).symm.trans ((hcompat j (by omega)).trans
              ((BC.Ty.compat_sanitize (hwfτs _ (List.getElem_mem _)).closed []).trans hc))
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
            omega
          · intro k hk hk'
            have hk₀ : k < (T_d.fieldTypes n αs' τs').length := by
              simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen hk' ⊢
              omega
            have hk₁ : k < (List.map (BC.Ty.sanitize []) (T_d.fieldTypes n αs' τs')).length := by
              simpa only [List.length_map] using hk₀
            have he := end_getElem_eq hsf hk₁ (hendf k (by rw [← hsf]; exact hk₁))
            rw [getElem_map_san] at he
            exact ih k (by omega) hctx
              (Values.BCWellFormed.get hwfv.2.2 k (by omega))
                (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.1)
                  (List.getElem?_eq_getElem (by omega)))
                (fun η hη => hhid η (by
                  simp only [Value.hidden, List.mem_append]
                  exact Or.inr (Values.mem_hidden_getElem _ hη)))
                (hfh.child (e := .field k) (List.getElem?_eq_getElem (by grind)))
              (hendsυ k (by omega)) he
              (BC.TypeDecl.fieldTypes_wellFormed hD hd hwfτ k hk₀)
              (Values.AllValidLifetimes.get hvv.adt_vs k (by omega))
      | _ => simp only [reduceCtorEq] at *
  | folded hv hne hs =>
      rename_i Γ₀ v₀ τ₀ θ₀ T n αs τs υs ηs ζ φ
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨⟨T_d, hd, -, hα, hτlen, -, -⟩, hτwf, -⟩ := hwfv
      cases hendv with
      | adt hsource hout hlenα hαs hlenτ hendsτ hθ hlenυ hendsυ hζ =>
          injection hsource with hT hn hcons hαs' hτs hυs hηs hζs hφ
          subst hT hn hτs hυs hηs hζs hφ hout hζ
          cases hαs'
          by_cases hkeep : ηs ≠ [] ∨ Ξ.endLft ζ ≠ none
          · -- the pinned initial header is ended with the value, and is well formed
            exact .folded rfl hkeep (shrEndLS hD hctx.endCtx hs (hα αs θ₀ rfl).2.2 hθ hend)
          · -- `W`: a fold anchor comes with hidden lifetimes, so `η⃗ ≠ []` keeps the value folded
            have hη : ηs ≠ [] := by
              rcases hne with hη | hζ
              · exact hη
              · exact hfh [] T n (some (αs, θ₀)) τs υs ηs ζ φ (.base rfl rfl) hζ
            exact absurd (Or.inl hη) hkeep
      | cons hsource => cases hsource
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hlenτV hcompat hlen hfields ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      obtain ⟨αs', ρs, vs', ζ', rfl, hζ', hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      rw [BC.LftCtx.endLft_none] at hζ'
      subst hζ'
      have hwfc := BC.Ty.WellFormed.cons_iff.mp hwfτ
      cases hend with
      | cons hsourceBC houtBC hlenBC hcompBC hlenμ hendsμ =>
          injection hsourceBC
          subst_vars
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hlenμ' := hlenμ
          simp only [List.length_map] at hlenμ'
          exact .cons rfl rfl
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => (hcompτ j (by omega)).symm.trans
              ((hcompat j (by omega)).trans
                ((BC.Ty.compat_sanitize (hwfc.1 _ (List.getElem_mem _)).closed []).trans
                  (by
                    have h := hcompBC j (by simp only [List.length_map]; omega)
                    rw [getElem_map_san] at h
                    exact h))))
            (hlenυ.symm.trans (hlen.trans hlenμ'))
            (fun k hk =>
              ih k (by grind) hctx
                (Values.BCWellFormed.get hwfv.2.2 k (by grind))
                (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.1)
                  (List.getElem?_eq_getElem (by grind)))
                (fun η hη => hhid η (by
                  simp only [Value.hidden, List.mem_append]
                  exact Or.inr (Values.mem_hidden_getElem _ hη)))
                (hfh.child (e := .field k) (List.getElem?_eq_getElem (by grind)))
                (hendsυ k (by grind))
                (endLifetimes_map_getElem _ (hendsμ k (by simp only [List.length_map]; grind)))
                (hwfc.2.2 _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv.adt_vs k (by grind)))
      | _ => simp only [reduceCtorEq] at *
  | variantsAdt hv hτ hd hlenα hlenτV hcompat hm hex hσ hlen hfields ih =>
      rename_i Γ₀ v₀ τ₀ T T_d n τs V αs' τs' σ vs
      subst hσ
      simp only [BC.TypeDecl.subst_field_getElem] at hfields ih
      rw [← BC.TypeDecl.length_fieldTypes (αs := αs') (τs := τs')] at hlen
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      have hwfS : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt)
          (τs'.map (BC.Ty.sanitize []))).WellFormedL D Δ.toBC := by
        have h := BC.Ty.WellFormedL.sanitize hD _ hwfτ.toL
        simpa only [BC.Ty.sanitize, BC.LftVar.map_sanitize_ofOpt] using h
      simp only [BC.Ty.sanitize, BC.LftVar.map_sanitize_ofOpt] at hend
      obtain ⟨ρs, vs', W, rfl, hlenτ, hlenυ, hcompτ, hendsυ, -⟩ := hendv.variants_inv
      cases hend with
      | adt hsourceBC houtBC hlenαBC hαsBC hlenBC hendsBC =>
          injection hsourceBC with hT hαs hτs
          rw [BC.LftVar.map_ofOpt_inj] at hαs
          subst hαs
          subst_vars
          obtain rfl := BC.endLftArgs_of_pointwise hlenαBC hαsBC
          /- Ending lifetimes on the *target* field types requires a `SubstWfOk`,
             hence the well-formedness of the sanitized BC target, supplied by
             the theorem's `hwfτ` hypothesis. -/
          have hwfTgt' :=
            ((BC.Ty.EndLifetimes.adt rfl rfl hlenαBC hαsBC hlenBC hendsBC).wellFormedL_compat
              hD (by
                refine ⟨fun α hα => ?_, BC.Tys.LC_iff.mpr fun w hw => ?_⟩
                · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
                  exact BC.LftVar.LC_ofOpt [] a
                · obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
                  exact BC.Ty.closedIn_sanitize w₀ []) (Δ := Δ.toBC)).1.mp hwfS
          obtain ⟨⟨T_d₀, hd₀, _, hlenTT⟩, hwfτsT⟩ := BC.Ty.WellFormedL.adt_iff.mp hwfS
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, _, hlenTT'⟩, hwfτs'T⟩ := BC.Ty.WellFormedL.adt_iff.mp hwfTgt'
          obtain rfl := hd.unique hd₁
          have hwfτs := (BC.Ty.WellFormed.adt_iff.mp hwfτ).2.1
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hsf := BC.TypeDecl.sanitize_fieldTypes hD hd n αs' τs'
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC) (n := n)
              (αs := αs')
              (hD.wellFormedCtors hd)
              ⟨hD, hlenTT, hlenTT', hwfτsT, hwfτs'T,
                by
                  refine List.ext_getElem (by simpa using hlenBC) ?_
                  intro j hj hj'
                  simp only [List.length_map] at hj hj'
                  have h := (hendsBC j (by simpa using hj)).shape.symm
                  rw [getElem_map_san] at h
                  simpa only [List.getElem_map] using h,
                fun w hw => by
                  obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
                  exact BC.Ty.closedIn_sanitize w₀ [],
                fun w hw => by
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
                  have hj' : j < (τs'.map (BC.Ty.sanitize [])).length := by omega
                  refine BC.Ty.EndLifetimes.closed hD (hendsBC j hj') ?_
                  rw [getElem_map_san]
                  exact BC.Ty.closedIn_sanitize _ []⟩
              (BC.AnnOk.of_ends hD hlenTT hlenBC
                (fun j hj => by
                  have hj' : j < τs'.length := by simpa using hj
                  have hw := hwfτs _ (List.getElem_mem hj')
                  rw [getElem_map_san, BC.Ty.sanitize_of_LC _ [] hw.closed]
                  exact hw)
                hendsBC)
              hlenBC hendsBC rfl
          refine .variantsAdtOld rfl rfl hd (by simpa [BC.endLftArgs] using hlenα)
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => ?_)
            hm hex rfl ?_ ?_
          · have hc := ((hendsBC j (by simp only [List.length_map]; omega)).wellFormedL_compat
              hD (by rw [getElem_map_san]; exact BC.Ty.closedIn_sanitize _ []) |>.2
                (hwfτsT _ (List.getElem_mem _)))
            rw [getElem_map_san] at hc
            exact (hcompτ j (by omega)).symm.trans ((hcompat j (by omega)).trans
              ((BC.Ty.compat_sanitize (hwfτs _ (List.getElem_mem _)).closed []).trans hc))
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
            omega
          · intro k hk hk'
            have hk₀ : k < (T_d.fieldTypes n αs' τs').length := by
              simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen hk' ⊢
              omega
            have hk₁ : k < (List.map (BC.Ty.sanitize []) (T_d.fieldTypes n αs' τs')).length := by
              simpa only [List.length_map] using hk₀
            have he := end_getElem_eq hsf hk₁ (hendf k (by rw [← hsf]; exact hk₁))
            rw [getElem_map_san] at he
            exact ih k (by omega) hctx
              (Values.BCWellFormed.get hwfv.2.2 k (by omega))
                (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed]
                                                 at hwwv; exact hwwv.2.2)
                  (List.getElem?_eq_getElem (by omega)))
              (fun η hη => hhid η (by
                simpa only [Value.hidden] using Values.mem_hidden_getElem _ hη))
              (hfh.child (e := .field k) (List.getElem?_eq_getElem (by omega)))
              (hendsυ k (by omega)) he
              (BC.TypeDecl.fieldTypes_wellFormed hD hd hwfτ k hk₀)
              (Values.AllValidLifetimes.get hvv.1 k (by omega))
      | _ => simp only [reduceCtorEq] at *
  | variantsCons hv hτ hlenτV hcompat hlen hfields ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Ty.sanitize] at hend
      obtain ⟨ρs, vs', W, rfl, hlenτ, hlenυ, hcompτ, hendsυ, -⟩ := hendv.variants_inv
      have hwfc := BC.Ty.WellFormed.cons_iff.mp hwfτ
      cases hend with
      | cons hsourceBC houtBC hlenBC hcompBC hlenμ hendsμ =>
          injection hsourceBC
          subst_vars
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hlenμ' := hlenμ
          simp only [List.length_map] at hlenμ'
          exact .variantsCons rfl rfl
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => (hcompτ j (by omega)).symm.trans
              ((hcompat j (by omega)).trans
                ((BC.Ty.compat_sanitize (hwfc.1 _ (List.getElem_mem _)).closed []).trans
                  (by
                    have h := hcompBC j (by simp only [List.length_map]; omega)
                    rw [getElem_map_san] at h
                    exact h))))
            (hlenυ.symm.trans (hlen.trans hlenμ'))
            (fun k hk =>
              ih k (by grind) hctx
                (Values.BCWellFormed.get hwfv.2.2 k (by grind))
                (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed]
                                                 at hwwv; exact hwwv.2.2)
                  (List.getElem?_eq_getElem (by grind)))
                (fun η hη => hhid η (by
                  simpa only [Value.hidden] using Values.mem_hidden_getElem _ hη))
                (hfh.child (e := .field k) (List.getElem?_eq_getElem (by grind)))
                (hendsυ k (by grind))
                (endLifetimes_map_getElem _ (hendsμ k (by simp only [List.length_map]; grind)))
                (hwfc.2.2 _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv.1 k (by grind)))
      | _ => simp only [reduceCtorEq] at *
  | variants hv hτ hd hlenτV hcompat hVlen hlk hlen hfields hσ hlenm hcm ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ; subst hσ
      rw [BC.Ty.sanitize_of_LC _ [] hwfτ.closed] at hend
      obtain ⟨ρs, vs', W, rfl, hlenρ, hlenυ, hcompτ, hendsυ, -⟩ := hendv.variants_inv
      have hwfTgt := (hend.wellFormedL_compat hD hwfτ.closed).1.mp hwfτ.toL
      obtain ⟨σs, V'', rfl, hlenσ, hcompσ, -, hnoneV, hlensV, hendsV⟩ :=
        BC.Ty.EndLifetimes.variants_inv hend
      obtain ⟨-, ⟨T_d', hd', -, hVlen', hlenF', hcompF'⟩, -⟩ :=
        BC.Ty.WellFormedL.variants_iff.mp hwfTgt
      obtain rfl := hd.unique hd'
      obtain ⟨μs', hlk'⟩ := Option.ne_none_iff_exists'.mp
        ((not_congr (hnoneV _)).mp (by rw [hlk]; exact Option.some_ne_none _))
      have hlenμ := hlensV _ _ _ hlk hlk'
      have hwfvar := hwfτ.variants_inv.2 _ _ hlk
      refine .variants rfl rfl hd (hlenρ.symm.trans (hlenτV.trans hlenσ)) (fun j hj => ?_)
        hVlen'.symm hlk' (hlenυ.symm.trans (hlen.trans hlenμ)) (fun k hk => ?_) rfl
        (fun m μ h => (hlenF' m μ h.2).symm) (fun m μ h => hcompF' m μ h.2)
      · exact (hcompτ j (by omega)).symm.trans ((hcompat j (by omega)).trans
          (hcompσ j (by omega) (by omega)))
      · have hk₀ : k < vs'.length := hk
        have hkv : k < _ := hlenυ ▸ hk₀
        refine ih k hkv hctx (Values.BCWellFormed.get hwfv.2.2 k hkv)
          (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.2)
            (List.getElem?_eq_getElem hkv))
          (fun η hη => hhid η (by
            simpa only [Value.hidden] using Values.mem_hidden_getElem _ hη))
          (hfh.child (e := .field k) (List.getElem?_eq_getElem hkv))
          (hendsυ k hkv) ?_ (hwfvar k (by omega))
          (Values.AllValidLifetimes.get hvv.1 k hkv)
        rw [BC.Ty.sanitize_of_LC _ [] (hwfvar k (by omega)).closed]
        exact hendsV _ _ _ hlk hlk' k (by omega) (by omega)
  | consVariants hv hτ hd hlenτV hcompat hVlen hlk hlen hfields hσ hlenm hcm ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ; subst hσ
      rw [BC.Ty.sanitize_of_LC _ [] hwfτ.closed] at hend
      obtain ⟨αs', ρs, vs', ζ', rfl, hζ', hlenρ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      rw [BC.LftCtx.endLft_none] at hζ'
      subst hζ'
      have hwfTgt := (hend.wellFormedL_compat hD hwfτ.closed).1.mp hwfτ.toL
      obtain ⟨σs, V'', rfl, hlenσ, hcompσ, -, hnoneV, hlensV, hendsV⟩ :=
        BC.Ty.EndLifetimes.variants_inv hend
      obtain ⟨-, ⟨T_d', hd', -, hVlen', hlenF', hcompF'⟩, -⟩ :=
        BC.Ty.WellFormedL.variants_iff.mp hwfTgt
      obtain rfl := hd.unique hd'
      obtain ⟨μs', hlk'⟩ := Option.ne_none_iff_exists'.mp
        ((not_congr (hnoneV _)).mp (by rw [hlk]; exact Option.some_ne_none _))
      have hlenμ := hlensV _ _ _ hlk hlk'
      have hwfvar := hwfτ.variants_inv.2 _ _ hlk
      refine .consVariants rfl rfl hd (hlenρ.symm.trans (hlenτV.trans hlenσ)) (fun j hj => ?_)
        hVlen'.symm hlk' (hlenυ.symm.trans (hlen.trans hlenμ)) (fun k hk => ?_) rfl
        (fun m μ h => (hlenF' m μ h.2).symm) (fun m μ h => hcompF' m μ h.2)
      · exact (hcompτ j (by omega)).symm.trans ((hcompat j (by omega)).trans
          (hcompσ j (by omega) (by omega)))
      · have hk₀ : k < vs'.length := hk
        have hkv : k < _ := hlenυ ▸ hk₀
        refine ih k hkv hctx (Values.BCWellFormed.get hwfv.2.2 k hkv)
          (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.1)
            (List.getElem?_eq_getElem hkv))
          (fun η hη => hhid η (by
            simp only [Value.hidden, List.mem_append]
            exact Or.inr (Values.mem_hidden_getElem _ hη)))
          (hfh.child (e := .field k) (List.getElem?_eq_getElem hkv))
          (hendsυ k hkv) ?_ (hwfvar k (by omega))
          (Values.AllValidLifetimes.get hvv.adt_vs k hkv)
        rw [BC.Ty.sanitize_of_LC _ [] (hwfvar k (by omega)).closed]
        exact hendsV _ _ _ hlk hlk' k (by omega) (by omega)

/-- `SharedSubtypeVT.endLifetimesCtx` under structural well-formedness of the
    BC type only: local closure is not preserved along the BC subtyping premises
    the induction crosses. -/
theorem SharedSubtypeVT.endLifetimesCtxRec {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {v v' : Value} {τ τ' : BC.Ty}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hhid : ∀ η ∈ v.hidden, BC.LftLive Ξ η)
    (hwfτ : BC.Ty.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv)
    (hfh : v.FoldsHidden) :
    SharedSubtypeVT D Δ Γ' v' τ' :=
  hty.endLifetimesSan hD hctx hwfv hwwv hhid hfh hwfτ hendv (endSan_of_wf hwfτ hend) hvv

/-- LLBCα shared typing is preserved by target-context normalization
    in the runtime metadata and the observed BC type. -/
theorem SharedSubtypeVT.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {v v' : Value} {τ τ' : BC.Ty}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hhid : ∀ η ∈ v.hidden, BC.LftLive Ξ η)
    (hwfτ : BC.Ty.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv)
    (hfh : v.FoldsHidden) :
    SharedSubtypeVT D Δ Γ' v' τ' :=
  hty.endLifetimesCtxRec hD hctx hwfv hwwv hhid hwfτ hendv hend hvv hfh

private theorem SharedSubtypeVT.endLifetimes {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed)
    {Alpha : Finset Lifetime}
    {v v' : Value} {τ τ' : BC.Ty}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hhid : ∀ η ∈ v.hidden, BC.LftLive (Γ.kill Alpha) η)
    (hwfτ : BC.Ty.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D (Γ.kill Alpha) v')
    (hend : τ.EndLifetimes D (Γ.kill Alpha) τ') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) (hfh : v.FoldsHidden) :
    SharedSubtypeVT D Δ (Γ.kill Alpha) v' τ' :=
  hty.endLifetimesCtx hD SharedEndCtx.ofGroup hwfv hwwv hhid hwfτ hendv hend hvv hfh

end BorrowCheck.LLBCA

end
