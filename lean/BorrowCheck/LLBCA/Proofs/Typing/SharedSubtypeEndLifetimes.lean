module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.BC.Proofs.ExtEndLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBoundedDef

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
    SharedEndCtx Γ (Γ.killSet Alpha) (Γ.killSet Alpha) where
  endCtx := BC.EndCtx.of_killSet Γ Alpha
  endedDead := by
    intro α hα
    exact hα

private theorem SharedEndCtx.kill
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ) (α : Option Lifetime) :
    SharedEndCtx (Γ.kill α)
      (Γ'.kill (BC.LftCtx.endLft Ξ α)) Ξ where
  endCtx := by
    rw [LftCtx.kill_toLftCtx, LftCtx.kill_toLftCtx]
    exact hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    rw [LftCtx.kill_toLftCtx]
    exact (hctx.endedDead hβ).kill_mono _
private theorem SharedEndCtx.lftLeLeft
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' (BC.LftCtx.endLft Ξ α) β := by
  by_cases hβ : BC.LftDead Ξ β
  · have hmapped := hctx.endCtx.lftLe h
    have hdead : BC.LftDead Γ' (BC.LftCtx.endLft Ξ α) := by
      exact BC.LftDead.leDead .empty (by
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
    {f f' t : BC.Value} {ts ts' : List BC.Value}
    (hf : BC.Value.EndLifetimes D Ξ f f')
    (hlen : ts.length = ts'.length)
    (hs : ∀ i (hi : i < ts.length), BC.Value.EndLifetimes D Ξ ts[i] ts'[i])
    (ht : t ∈ f :: ts) :
    ∃ t' ∈ f' :: ts', BC.Value.EndLifetimes D Ξ t t' := by
  apply List.exists_of_mem_left_indexed (xs := f :: ts) (ys := f' :: ts') (by simp [hlen]) _ ht
  intro i hi
  cases i with
  | zero => exact hf
  | succ i => exact hs i (by simpa using hi)

private theorem mutBorrow_end_normalized {D : BC.DeclCtx} {Ξ : LftCtx}
    {β : Option Lifetime} {p p' c c' : BC.Value}
    (hp : BC.Value.EndLifetimes D Ξ p p') (hc : BC.Value.EndLifetimes D Ξ c c') :
    BC.Value.EndLifetimes D Ξ (.mutBorrow β p c)
      (.mutBorrow (BC.LftCtx.endLft Ξ β) p' c') := by
  by_cases hd : BC.LftDead Ξ β
  · rw [BC.LftCtx.endLft, if_pos hd]
    exact BC.Value.EndLifetimes.mutBorrowDead rfl rfl hd hp hc
  · rw [BC.LftCtx.endLft, if_neg hd]
    exact BC.Value.EndLifetimes.mutBorrowLive rfl rfl (liveNonempty_of_not_dead hd) hp hc

/-- Ending a value keeps it compatible with a type its BC conversion is compatible
    with: both are compatible with the ending of the conversion. -/
private theorem CompatType.endValue {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Ξ v') :
    CompatType D v' τ := by
  have hwfsrc := hwfv.toBC_layout
  obtain ⟨τ'_v, hbc⟩ := BC.Value.existsEndLifetimes (Δ := Δ.toBC) hD Ξ v.toBC
    hwfsrc.toWF
  have hsub := hendv.toBCSubtype hD hwfsrc.toL (hwfsrc.closed _) hbc
  have hwfend := (hbc.wellFormedL_iff hD (hwfsrc.closed _)).mp hwfsrc.toL
  have hc₁ := hsub.toCompatRec_target hD hwfend (hbc.closed hD (hwfsrc.closed _))
  have hc₂ : BC.Compat D v.toBC τ'_v := (hbc.wellFormedL_compat hD).2 hwfsrc.toL
  exact hc₁.trans (hc₂.symm.trans hcompat)

/-- Ending a value and a type it is compatible with keeps them compatible. -/
theorem CompatType.endLifetimes {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.toBC.WellFormed D Δ.toBC)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') :
    CompatType D v' τ' := by
  obtain ⟨τ'_v, hbc⟩ := BC.Value.existsEndLifetimes hD Ξ v.toBC hwfv
  have hsub := hendv.toBCSubtype hD hwfv.toL hwfv.closed hbc
  have hwfend := hbc.wf_fwd hD hwfv
  have hc₁ := hsub.toCompatRec_target hD hwfend.toL
  exact hc₁.trans (BC.Compat.endLifetimes hD hcompat hwfv hbc hend)

private theorem Value.EndLifetimes.deadMutBorrow_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c,
      out = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c ηs ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c_0.EndLifetimes D Ξ τ'_c_0 ∧ τ_c.EndLifetimes D Ξ τ'_c := by
  cases h with
  | deadMutBorrow hsource hout hp₀ hp hc₀ hc =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, rfl, hp₀, hp, hc₀, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.shrBorrow_inv
    {Ξ : LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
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
    {τ₀ τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.deadShrBorrow α τ₀ τ) out) :
    ∃ τ'₀ τ', out = .deadShrBorrow α τ'₀ τ' ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | deadShrBorrow hsource hout hb₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hb₀, hb⟩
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
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.mutLoan vis ℓ α₀ α τ_f τs) out) :
    ∃ τ'_f τs', out = .mutLoan vis ℓ α₀ α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | mutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_inv
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) out) :
    ∃ τ'_f τs', out = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Ξ Α_c) α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | cyclicMutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_inv
    {Ξ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v out : Value}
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
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.virtualMutLoan α₀ α v τ_f τs) out) :
    ∃ v' τ'_f τs',
      out = .virtualMutLoan α₀ α v' τ'_f τs' ∧
      v.EndLifetimes D Ξ v' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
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
    {Ξ : LftCtx} {τ : BC.Value} {out : Value}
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
    {Ξ : LftCtx} {v : Value} {τ : BC.Value}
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

private theorem BC.Value.EndLifetimes.mutLoan_normalized
    {Ξ : LftCtx} {β : Option Lifetime} {τ τ' : BC.Value}
    (hend : τ.EndLifetimes D Ξ τ') :
    (BC.Value.mutLoan β τ).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ β) τ') := by
  by_cases hβ : BC.LftDead Ξ β
  · rw [BC.LftCtx.endLft, if_pos hβ]
    exact BC.Value.EndLifetimes.mutLoanDead rfl rfl hβ hend
  · rw [BC.LftCtx.endLft, if_neg hβ]
    exact BC.Value.EndLifetimes.mutLoanLive rfl rfl (liveNonempty_of_not_dead hβ) hend

/-- ADT ending preserves the constructor flag and field structure, and
    transports well-formed annotations by compatibility. -/
private theorem Value.EndLifetimes.adt_inv {Δ : TyVarCtx} {Ξ : LftCtx}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {v' : Value}
    (hD : D.WellFormed) (hargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (h : Value.EndLifetimes D Ξ (.adt T n cons αs? τs vs ηs) v') :
    ∃ αs' ρs vs', v' = .adt T n cons αs' ρs vs' ηs ∧
      ∃ hlenτ : τs.length = ρs.length, ∃ hlenvs : vs.length = vs'.length,
        (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) ∧
        ∀ k (hk : k < vs.length), Value.EndLifetimes D Ξ vs[k] vs'[k] := by
  cases h with
  | adt hsource hout _ _ hlenτ hendsτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlenτ, hlenvs,
        fun j hj => ((hendsτ j hj).wellFormedL_compat hD
          (hargs _ (List.getElem_mem hj)).closed).2 (hargs _ (List.getElem_mem hj)).toL,
        hendsvs⟩
  | cons hsource hout hlenτ hcompτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlenτ, hlenvs, hcompτ, hendsvs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.symbolic_inv {Ξ : LftCtx} {s : SymbolId}
    {vis : Bool} {l : Literal} {out : Value}
    (h : (Value.lit (some (s, vis)) l).EndLifetimes D Ξ out) :
    out = .lit (some (s, vis)) l := by
  cases h with
  | lit he ho => cases he; exact ho
  | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrow he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrow he
  | resLoan he | resBorrow he | activatedResLoan he | ghost he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | ifThenElse he | fnPtr he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {Ξ : LftCtx} {s : SymbolId}
    {b : Bool} {v : Value} {τ_i_0 τ : BC.Value} {out : Value}
    (h : (Value.ifThenElse s b v τ_i_0 τ).EndLifetimes D Ξ out) :
    ∃ v' τ'_i_0 τ', out = .ifThenElse s b v' τ'_i_0 τ' ∧
      v.EndLifetimes D Ξ v' ∧ τ_i_0.EndLifetimes D Ξ τ'_i_0 ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | ifThenElse he ho hv hi ht => cases he; exact ⟨_, _, _, ho, hv, hi, ht⟩
  | lit he | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrow he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrow he
  | resLoan he | resBorrow he | activatedResLoan he | ghost he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | fnPtr he => cases he

private theorem bcSymbolicEnd_inv {Ξ : LftCtx} {s : SymbolId}
    {l : BC.Literal.Ty} {out : BC.Value}
    (h : (BC.Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | ifThenElse he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he => cases he

private theorem bcConditionalEnd_inv {Ξ : LftCtx} {s : SymbolId}
    {τ₀ τ₁ out : BC.Value} (h : (BC.Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ a b, out = .ifThenElse s a b ∧
      τ₀.EndLifetimes D Ξ a ∧ τ₁.EndLifetimes D Ξ b := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | symbolic he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he => cases he

/-- The field values of a valid ADT value are valid. -/
private theorem Value.AllValidLifetimes.adt_vs {Γ : BC.LftCtx} {T : String} {n : Nat}
    {b : Bool} {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime}
    (h : (Value.adt T n b αs τs vs ηs).AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h.1
  | some αs => exact h.2.2.1

section SanitizedEnding

variable {Δb : BC.TyVarCtx}

/-- The sanitization of a well-formed value is well formed (it is the value). -/
private theorem wf_sanitize {a : BC.Value} (ha : a.WellFormed D Δb) :
    (a.sanitize []).WellFormed D Δb := by
  rw [BC.Value.sanitize_of_LC a [] ha.closed]; exact ha

/-- An ending of the sanitization of a well-formed value is well formed. -/
private theorem endSan_wf (hD : D.WellFormed) {Ξ : BC.LftCtx} {a a' : BC.Value}
    (ha : a.WellFormed D Δb) (h : (a.sanitize []).EndLifetimes D Ξ a') :
    a'.WellFormed D Δb :=
  h.wf_fwd hD (wf_sanitize ha)

/-- A closed value is its own sanitization. -/
private theorem endSan_of_wf {Ξ : BC.LftCtx} {a a' : BC.Value} (ha : a.WellFormed D Δb)
    (h : a.EndLifetimes D Ξ a') : (a.sanitize []).EndLifetimes D Ξ a' := by
  rw [BC.Value.sanitize_of_LC a [] ha.closed]; exact h

/-- Extended subtyping from a value closed outside its layout annotations to an
    ending of a sanitized target. -/
private theorem extEndLS (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value}
    (h : BC.ExtSubtype D Δb (.ext Γ) ∅ m a b) (ha : a.WellFormed D Δb)
    (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    BC.ExtSubtype D Δb (.ext Γ') ∅ (m.endLft Ξ) a' b' :=
  h.endLifetimesSan hD hctx ha.toL (endSan_of_wf ha h₀) h₁ ha.closed
    ((BC.ExtSubtype.closed_iff hD h).mp ha.closed)

/-- Extended subtyping from an ending of a sanitized source to a value closed
    outside its layout annotations. -/
private theorem extEndSL (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value}
    (h : BC.ExtSubtype D Δb (.ext Γ) ∅ m a b) (ha : a.WellFormed D Δb)
    (h₀ : (a.sanitize []).EndLifetimes D Ξ a') (h₁ : b.EndLifetimes D Ξ b') :
    BC.ExtSubtype D Δb (.ext Γ') ∅ (m.endLft Ξ) a' b' :=
  h.endLifetimesSan hD hctx ha.toL h₀ (endSan_of_wf (h.wf_fwd hD ha) h₁) ha.closed
    ((BC.ExtSubtype.closed_iff hD h).mp ha.closed)

/-- Compatibility with a sanitized type. -/
private theorem compat_s0 (hD : D.WellFormed) {a b : BC.Value} (h : BC.Compat D a b)
    (ha : a.WellFormed D Δb) : BC.Compat D a (b.sanitize []) := by
  rw [BC.Value.sanitize_of_LC b [] ((h.closed_iff hD).mp ha.closed)]
  exact h

/-- `extEndLS` for a source that is only a well-formed layout. -/
private theorem extEndLSLayout (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx}
    (hctx : BC.EndCtx Γ Γ' Ξ) {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value}
    (h : BC.ExtSubtype D Δb (.ext Γ) ∅ m a b) (ha : a.WellFormedLayout D Δb)
    (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    BC.ExtSubtype D Δb (.ext Γ') ∅ (m.endLft Ξ) a' b' := by
  have hca : a.Closed := ha.closed _
  refine h.endLifetimesSan hD hctx ha.toL ?_ h₁ hca ((BC.ExtSubtype.closed_iff hD h).mp hca)
  rw [BC.Value.sanitize_of_LC a [] hca]; exact h₀

/-- `compat_s0` for a source that is only a well-formed layout. -/
private theorem compat_s0Layout (hD : D.WellFormed) {a b : BC.Value} (h : BC.Compat D a b)
    (ha : a.WellFormedLayout D Δb) : BC.Compat D a (b.sanitize []) := by
  rw [BC.Value.sanitize_of_LC b [] ((h.closed_iff hD).mp (ha.closed _))]
  exact h

/-- Ending lifetimes in the whole-borrow premise of `SharedSubtype-SharedBorrow` /
    `-DeadSharedBorrow`: the value keeps the borrow's lifetime `α^?`, while BC ends it
    (`end_Ξ(α^?)`, below `α^?`). -/
private theorem shrBorrowEnd (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx}
    (hctx : BC.EndCtx Γ Γ' Ξ) {m : BC.ExtSubtypeMode} {α : Option Lifetime}
    {τ₀ τ'₀ b b' : BC.Value}
    (h : BC.ExtSubtype D Δb (.ext Γ) ∅ m (.shrBorrow α τ₀) b) (hw₀ : τ₀.WellFormed D Δb)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    BC.ExtSubtype D Δb (.ext Γ') ∅ (m.endLft Ξ) (.shrBorrow α τ'₀) b' := by
  have hend₀ : (BC.Value.shrBorrow α τ₀).EndLifetimes D Ξ
      (.shrBorrow (Ξ.endLft α) τ'₀) := by
    by_cases hd : BC.LftDead Ξ α
    · exact .shrBorrowDead rfl (by simp [BC.LftCtx.endLft, hd]) hd h₀
    · have hl : BC.LftLiveNonempty Ξ α := by
        cases α with
        | none => exact absurd .empty hd
        | some a =>
            by_contra hn
            exact hd (.mem hn)
      exact .shrBorrowLive rfl (by simp [BC.LftCtx.endLft, hd]) hl h₀
  have hstep := extEndLS hD hctx h
    (BC.Value.WellFormed.shrBorrow_iff.mpr
      ⟨hw₀, by simp⟩) hend₀ h₁
  have hge : BC.LftGe Γ' α (Ξ.endLft α) := by
    by_cases hd : BC.LftDead Ξ α
    · simp only [BC.LftCtx.endLft, hd, if_true]
      exact .deadLe .empty
    · simp only [BC.LftCtx.endLft, hd, if_false]
      exact BC.LftLe.refl rfl
  have hpre : BC.ExtSubtype D Δb (.ext Γ') ∅ (m.endLft Ξ) (.shrBorrow α τ'₀)
      (.shrBorrow (Ξ.endLft α) τ'₀) :=
    .shrBorrow rfl rfl hge
      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
      (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _)
  exact BC.ExtSubtype.trans_ext hpre hstep

end SanitizedEnding

/-- An element of a sanitized list. -/
private theorem getElem_map_san {xs : List BC.Value} {i : Nat}
    (hi : i < (xs.map (BC.Value.sanitize [])).length) :
    (xs.map (BC.Value.sanitize []))[i] = (xs[i]'(by simpa using hi)).sanitize [] :=
  List.getElem_map ..

/-- An ending of an element of a list, read in an equal list. -/
private theorem end_getElem_eq {Ξ : LftCtx} {L L' : List BC.Value} (hL : L = L') {k : Nat}
    (hk : k < L.length) {y : BC.Value} (h : BC.Value.EndLifetimes D Ξ (L'[k]'(hL ▸ hk)) y) :
    BC.Value.EndLifetimes D Ξ L[k] y := by
  subst hL
  exact h

/-- The ending of an element of a sanitized list. -/
private theorem endLifetimes_map_getElem {Ξ : LftCtx} {xs : List BC.Value} {y : BC.Value}
    {i : Nat} (hi : i < (xs.map (BC.Value.sanitize [])).length)
    (h : BC.Value.EndLifetimes D Ξ (xs.map (BC.Value.sanitize []))[i] y) :
    BC.Value.EndLifetimes D Ξ ((xs[i]'(by simpa using hi)).sanitize []) y := by
  rwa [List.getElem_map] at h

/-- The normalized ending of a sanitized mutable loan. -/
private theorem mutLoan_sanEnd {Ξ : LftCtx} {β : Option Lifetime} {τ τ' : BC.Value}
    (h : (τ.sanitize []).EndLifetimes D Ξ τ') :
    ((BC.Value.mutLoan β τ).sanitize []).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ β) τ') := by
  simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
  exact BC.Value.EndLifetimes.mutLoan_normalized h

/-- The normalized ending of a sanitized mutable borrow. -/
private theorem mutBorrow_sanEnd {Ξ : LftCtx} {β : Option Lifetime} {p p' c c' : BC.Value}
    (hp : (p.sanitize []).EndLifetimes D Ξ p') (hc : (c.sanitize []).EndLifetimes D Ξ c') :
    ((BC.Value.mutBorrow β p c).sanitize []).EndLifetimes D Ξ
      (.mutBorrow (BC.LftCtx.endLft Ξ β) p' c') := by
  simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
  exact mutBorrow_end_normalized hp hc

/-- The ending of a sanitized literal type. -/
private theorem litSanEnd {Ξ : LftCtx} (l : BC.Literal.Ty) :
    ((BC.Value.lit l).sanitize []).EndLifetimes D Ξ (.lit l) := by
  simp only [BC.Value.sanitize]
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

/-- `SharedSubtypeVTB.endLifetimesCtxRec` towards the sanitized target: the
    observed BC type is ended through its sanitized form, so that the BC types
    the rules existentially choose (lifetimes of the views, promises and
    currents of reserved loans) need not be closed: every BC premise is
    transported between sanitized endpoints (`BC.SharedSubtype.endLifetimesSan`),
    the components of the value being closed by its validity. -/
private theorem SharedSubtypeVTB.endLifetimesSan {U : List (Option Lifetime)} {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {m : BC.ExtSubtypeMode} {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVTB D Δ U Γ m v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : (τ.sanitize []).EndLifetimes D Ξ τ') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVTB D Δ (U.map (BC.LftCtx.endLft Ξ)) Γ' (m.endLft Ξ) v' τ' := by
  revert hwfτ hvv
  revert v' τ'
  induction hty generalizing Γ' with
  | lit hv hτ hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases hend with
        | lit hsource hout =>
          injection hsource
          subst_vars
          exact .lit rfl rfl
            (hs.endLifetimesSan hD hctx.endCtx (by simp)
              (by simp only [BC.Value.sanitize]; exact .lit rfl rfl)
              (by simp only [BC.Value.sanitize]; exact .lit rfl rfl))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | symbolicElim hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [hendv.symbolic_inv, hend.lit_inv]
      exact .symbolicElim rfl rfl
        (ih hctx trivial (by ww_close) (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | symbolicSubtype hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [hendv.symbolic_inv, bcSymbolicEnd_inv hend]
      exact .symbolicSubtype rfl rfl
        (ih hctx trivial (by ww_close) (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | ifThenElseTrue hv hτ hs hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseTrue rfl rfl
        (ih hctx hwfv.1 (by ww_close) hw hea hwt.2.1 hvv.1)
        -- TODO(exadt-w3): as for `deadMutBorrow`, ending lifetimes in the pinned
        -- inactive-branch view `∃ X ⊆ Γ.live ∖ Γ.frozen, ⟨Γ, X, ∅⟩ ⊢^∃ τ_(i,0) ≤ τ'₁`
        -- (SharedSubtype-IfThenElse-True; `extEndLS` with bindable lifetimes).
        sorry
  | ifThenElseFalse hv hτ hi hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseFalse rfl rfl
        -- TODO(exadt-w3): as for `deadMutBorrow`, ending lifetimes in the pinned
        -- inactive-branch view `∃ X ⊆ Γ.live ∖ Γ.frozen, ⟨Γ, X, ∅⟩ ⊢^∃ τ_(i,0) ≤ τ'₀`
        -- (SharedSubtype-IfThenElse-False; `extEndLS` with bindable lifetimes).
        sorry
        (ih hctx hwfv.1 (by ww_close) hw heb hwt.2.2 hvv.1)
  | var hv hτ hcontains =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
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
      simp only [BC.Value.sanitize] at hend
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
                (hendsV i (by grind))
                (endLifetimes_map_getElem _ (hendsT i (by simp only [List.length_map]; grind)))
                (BC.Value.WellFormed.tuple_iff.mp hwfτ _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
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
          (by
            rw [BC.ExtSubtypeMode.endLft_strict]
            exact extEndSL hD hctx.endCtx hpromise
              (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
          (by
            rw [BC.ExtSubtypeMode.endLft_strict]
            exact ih hctx hwfv.2.2 (by ww_close) hendc hendc'
              (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.2.1 hvv.2.2.2.2)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, rfl, hendp₀, hendp, hendc₀, hendc⟩ :=
        hendv.deadMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadMutBorrow rfl rfl hle
        (by
          rw [BC.ExtSubtypeMode.endLft_strict]
          exact extEndSL hD hctx.endCtx hpromise
            (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
        -- TODO(exadt-w3): ending lifetimes in the pinned current view
        -- `∃ X ⊆ Γ.live ∖ Γ.frozen, ⟨Γ, X, ∅⟩ ⊢^∃ τ_c,0 ≤ τ'_c` (counterpart of
        -- `ExtSubtype.endLifetimesSan` with bindable lifetimes, choosing `X'` for `Γ'`).
        sorry
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'''_p, τ'''_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, v'_c, rfl, hendp₀, hendp, hendc₀, hendc,
        hendInner⟩ := hendv.cyclicMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .cyclicMutBorrow rfl rfl hle
        (by
          rw [BC.ExtSubtypeMode.endLft_strict]
          exact extEndSL hD hctx.endCtx hpromise
            (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
        -- TODO(exadt-w3): as for `deadMutBorrow`, ending lifetimes in the pinned
        -- current view with bindable lifetimes.
        sorry
  | shrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      have hendT := hend
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.shrBorrow_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .shrBorrow rfl rfl hle
        (shrBorrowEnd (α := some _) hD hctx.endCtx hshared hwfv.1 hend₀ hendT)
  | deadShrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      have hendT := hend
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.deadShrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadShrBorrow rfl rfl hle (shrBorrowEnd hD hctx.endCtx hshared hwfv.2 hend₀ hendT)
  | fnPtr hv hτ' hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ'
      have hendS := hend
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | fnPtr hv ho hτs hτ hτf hτ₀ =>
          cases hv
          subst ho
          obtain rfl := list_eq_map_of_getElem hτs hτ
          obtain ⟨τe, τo, w, rfl, -⟩ := hend.fnPtr_inv
          simp only [Value.WeakWellFormed] at hwwv
          obtain ⟨-, -, _, -, -, -, -, hwfn⟩ := hwwv
          exact .fnPtr rfl rfl (extEndLS hD hctx.endCtx hs hwfn hτ₀ hendS)
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv ha hb hp hcurrent hmem hshared ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have ha' := ha
      have hb' := hb
      have hwres := hshared.wf_bwd hD hwfτ
      have hwview := BC.Value.WellFormed.resLoan_iff.mp hwres
      cases hendv with
      | resLoan hv ho hep hec hef hlen hes =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          obtain ⟨p', hep'⟩ := BC.Value.existsEndLifetimes hD Ξ _ (wf_sanitize hwview.2.2.1)
          obtain ⟨c', hec'⟩ := BC.Value.existsEndLifetimes hD Ξ _ (wf_sanitize hwview.2.2.2.1)
          have hsrc := endSan_of_wf hwview.2.2.2.2.1 heview
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres.toL
            (by
              simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Value.EndLifetimes.resLoan rfl rfl rfl rfl hep' hec' hsrc) hend
          exact .resLoan rfl (hctx.lftLeLeft ha') (hctx.lftLeRight hb')
            ((compat_s0 hD hp hwfv.2.2.2.2.1).endLifetimesRec hD hwfv.2.2.2.2.1.toL hep hep')
            (by
              rw [BC.ExtSubtypeMode.endLft_strict]
              exact ih hctx hwfv.2.1 (by ww_close) hec hec' hwview.2.2.2.1 hvv.2.2.2.2.1)
            hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resBorrow hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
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
          have hwview := BC.Value.WellFormed.resBorrow_iff.mp hwres
          obtain ⟨f', hef'⟩ := BC.Value.existsEndLifetimes hD Ξ _ (wf_sanitize hwview.2.2.1)
          have hsrc := endSan_of_wf hwview.2.1 heview
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres.toL
            (by
              simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Value.EndLifetimes.resBorrow rfl rfl rfl rfl hsrc hef') hend
          exact .resBorrow rfl (hctx.lftLeRight ha') (hctx.lftLeLeft hb') hmem'
            (by
              rw [BC.ExtSubtypeMode.endLft_strict]
              exact extEndSL hD hctx.endCtx hf hwview.2.2.1 hef' hef₀) hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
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
          have hsrc := endSan_of_wf (BC.Value.WellFormed.mutLoan_iff.mp hwres).1 heview
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres.toL
            (by
              simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Value.EndLifetimes.mutLoan_normalized hsrc) hend
          exact .cyclicResLoan rfl (hctx.lftLeRight hb') hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | ghost hv | activatedResBorrow hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | cyclicResBorrow hv hτ hb hmem hf hcurrent =>
      rename_i Γ₀ m₀ v₀ τ₀ f fview p cview view ts ℓ Α_c β₀ β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hb' := hb
      obtain ⟨f', c', ho, hef', hec'⟩ := hend.mutBorrow_inv
      rw [ho]
      cases hendv with
      | cyclicResBorrow hv hov hep hlen hes hef₀ _ =>
          cases hv
          subst hov
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          have hwview : BC.Value.WellFormed D Δ.toBC view := by
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact hwfv.2.2.1
            · exact hwfv.2.2.2 _ hm
          exact .cyclicResBorrow rfl rfl (hctx.lftLeLeft hb') hmem'
            (by
              rw [BC.ExtSubtypeMode.endLft_strict]
              exact extEndSL hD hctx.endCtx hf
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hef' hef₀)
            (by
              rw [BC.ExtSubtypeMode.endLft_strict]
              exact extEndLS hD hctx.endCtx hcurrent hwview heview hec')
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | ghost hv | activatedResBorrow hv
      | cyclicResLoan hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | activatedResLoan hv hτ hd hp hc hi ih =>
      rename_i Γ₀ v₀ l τ₀ p pview c cview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      cases hend with
      | resLoan hsource hout hα hβ hep' hec' hef' =>
          injection hsource
          subst_free
          cases hendv with
          | activatedResLoan hv ho hep hec hef hel =>
              cases hv
              subst ho
              have hsourceWF := hwfv.1
              simp only [Value.toBC, BC.Value.WellFormedLayout.resLoan_iff] at hsourceWF
              have htargetWF := hwfτ
              rw [BC.Value.WellFormed.resLoan_iff] at htargetWF
              have hi' := ih hctx hwfv.2 (by ww_close) hel (mutLoan_sanEnd hef')
                (BC.Value.WellFormed.mutLoan_iff.mpr ⟨htargetWF.2.2.2.2.1, htargetWF.2.2.2.2.2.2⟩) hvv.2.2.1
              have hd' : BC.LftDead Γ' _ := hctx.endCtx.lftDead hd
              exact .activatedResLoan rfl rfl hd'
                ((compat_s0Layout hD hp hsourceWF.2.2.1).endLifetimesRec hD hsourceWF.2.2.1.toL
                  hep hep')
                (by
                  rw [BC.ExtSubtypeMode.endLft_strict]
                  exact extEndLSLayout hD hctx.endCtx hc hsourceWF.2.2.2.1 hec hec') hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
          | resLoan hv | resBorrow hv | activatedResBorrow hv | ghost hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resBorrow hv | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv
  | activatedResBorrow hv hτ hi ih =>
      rename_i Γ₀ v₀ b τ₀ p pview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      cases hend with
      | resBorrow hsource hout hα hβ hep' hef' =>
          injection hsource
          subst_free
          cases hendv with
          | activatedResBorrow hv ho hep hef heb =>
              cases hv
              subst ho
              have hwft := hwfτ
              rw [BC.Value.WellFormed.resBorrow_iff] at hwft
              have hi' := ih hctx hwfv.2 (by ww_close) heb (mutBorrow_sanEnd hef' hep')
                (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hwft.1.symm, hwft.2.2.1, hwft.2.1, hwft.2.2.2.2⟩)
                hvv.2.2.1
              exact .activatedResBorrow rfl rfl hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
          | resLoan hv | resBorrow hv | activatedResLoan hv | ghost hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv
  | activatedResLoanSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResLoan hv ho hep hec hef hel =>
          cases hv
          subst ho
          exact .activatedResLoanSkip rfl (ih hctx hwfv.2 (by ww_close) hel hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResBorrow hv | ghost hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | ghost hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | ghost hv ho hel =>
          cases hv
          subst ho
          exact .ghost rfl (ih hctx hwfv (by ww_close) hel hend hwfτ hvv)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | activatedResBorrowSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResBorrow hv ho hep hef heb =>
          cases hv
          subst ho
          exact .activatedResBorrowSkip rfl (ih hctx hwfv.2 (by ww_close) heb hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | ghost hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | @mutLoan U₀ Γ₀ m₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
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
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Value.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .mutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | @cyclicMutLoan U₀ Γ₀ m₀ v₀ τ₀ vis ℓ Α_c α β τ_f τ_view τ_seq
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
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Value.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .cyclicMutLoan (β := BC.LftCtx.endLft Ξ β) rfl hmem'
        -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates its view through the
        -- pinned relation `pn`; as for `deadMutBorrow`, ending lifetimes in a pinned relation
        -- (steps with bindable lifetimes) is the counterpart of `ExtSubtype.endLifetimesSan`
        -- still missing.
        sorry
  | @virtualMutLoan U₀ Γ₀ m₀ v₀ τ₀ α₀ α β v_inner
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
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.2.1
        · exact hwfv.2.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Value.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα')
        (by
          rw [BC.ExtSubtypeMode.endLft_strict]
          exact ih hctx hwfv (by ww_close) hendInner hend'
            (BC.Value.WellFormed.mutLoan_iff.mp hwfτ).1 hvv.2)
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      exact .virtualMutLoanSkip rfl (ih hctx hwfv.1 (by ww_close) hendInner hend hwfτ hvv.2.2.1)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      exact .fakeMutLoanSkip rfl (ih hctx hwfv (by ww_close) hendInner hend hwfτ hvv.2)
  | shrLoan hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (ih hctx hwfv (by ww_close) hendInner hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ).1 hvv.2)
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.box_inv
      cases hend with
      | box hsource hout hend' =>
        injection hsource
        subst_vars
        exact .box rfl rfl (ih hctx hwfv (by ww_close) hendInner hend'
          (BC.Value.WellFormed.box_iff.mp hwfτ) hvv)
      | _ => simp only [reduceCtorEq] at *
  | @botBot U₀ Γ₀ m₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        rw [BC.Value.sanitize_of_LC _ [] (BC.Value.WellFormed.bot_iff.mp hwfτ).closed] at hcb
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
      exact .botEnter rfl (ih hctx hwfv.2 (by ww_close) hendInner hend hwfτ hvv)
  | bot hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        rw [BC.Value.sanitize_of_LC _ [] (BC.Value.WellFormed.bot_iff.mp hwfτ).closed] at hcb
        /- `End-Bottom` relates the stored annotations by `Compat` rather than
           by `EndLifetimes`, so we end the value and then compose with `hcb`. -/
        have hc := hcompat.endValue hD hwfv hendv
        exact .bot rfl (BC.Compat.trans hc hcb)
      | _ => simp only [reduceCtorEq] at *
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      exact .shrLoanLeft rfl (ih hctx hwfv (by ww_close) hendInner hend hwfτ hvv.2)
  | @mutLoanRight U₀ Γ₀ m₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      have hk := hctx.kill α
      have hi := ih hk hwfv (by ww_close) hendv hend'
        (BC.Value.WellFormed.mutLoan_iff.mp hwfτ).1 hvv
      exact .mutLoanRight rfl hi
  | shrLoanRight hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanRight rfl
        (ih hctx hwfv (by ww_close) hendv hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ).1 hvv)
  | resLoanDeadRight hτ hd hpc hcf hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      rw [BC.Value.WellFormed.resLoan_iff] at hwfτ
      cases hend with
      | resLoan hsource hout hα hβ hep hec hef =>
          injection hsource
          subst_free
          have hi' := ih hctx hwfv (by ww_close) hendv (mutLoan_sanEnd hef)
            (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hwfτ.2.2.2.2.1, hwfτ.2.2.2.2.2.2⟩) hvv
          have hd' := hctx.endCtx.lftDead hd
          exact .resLoanDeadRight rfl hd'
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hpc)
              (BC.Value.WellFormedL.sanitize hD _ hwfτ.2.2.1.toL) hep hec
              (BC.Value.closedIn_sanitize _ []))
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hcf)
              (BC.Value.WellFormedL.sanitize hD _ hwfτ.2.2.2.1.toL) hec hef
              (BC.Value.closedIn_sanitize _ [])) hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resBorrow hs | box hs | bot hs | fnPtr hs => cases hs
  | resBorrowRight hτ hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      rw [BC.Value.WellFormed.resBorrow_iff] at hwfτ
      cases hend with
      | resBorrow hsource hout hα hβ hep hef =>
          injection hsource
          subst_free
          have hi' := ih hctx hwfv (by ww_close) hendv (mutBorrow_sanEnd hef hep)
            (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hwfτ.1.symm, hwfτ.2.2.1, hwfτ.2.1, hwfτ.2.2.2.2⟩) hvv
          exact .resBorrowRight rfl hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resLoan hs | box hs | bot hs | fnPtr hs => cases hs
  | mutBorrowExists =>
      -- TODO(exadt-w3): SharedSubtype-MutableBorrow-Exists: the mode
      -- `cross(Γ, m, β^?)` of the inner premise is not transported by ending
      -- lifetimes (the comparisons of `cross` are not reflected by `EndCtx`).
      sorry
  | cyclicMutBorrowExists =>
      -- TODO(exadt-w3): as for `mutBorrowExists` (mode `cross(Γ, m, β^?)`).
      sorry
  | deadMutBorrowExists =>
      -- TODO(exadt-w3): as for `mutBorrowExists` (mode `cross(Γ, m, β^?)`).
      sorry
  | mutLoanRightExists =>
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists: end the view premise (IH) and
      -- the extended-subtyping step `τ₁ ≤ &mut_loan α^? τ'` in `shared-exists(ρ^?)`
      -- (`ExtSubtype.endLifetimesSan`).
      sorry
  | resBorrowRightExists =>
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists: end the view premise (IH)
      -- and the extended-subtyping step `τ₁ ≤ &res α^? τ_p β^? τ_f` in `shared-exists(ρ^?)`
      -- (`ExtSubtype.endLifetimesSan`).
      sorry
  | lower hm hle hU hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hm
      refine .lower rfl (hctx.endCtx.lftLe hle) ?_ (ih hctx hwfv hwwv hendv hend hwfτ hvv)
      intro u hu
      obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
      exact hctx.endCtx.lftLe (hU u₀ hu₀)
  | mutLoanExists =>
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Exists: `ρ^? ≤ β^?` and the premise in
      -- `shared-exists(ρ^?)` after ending lifetimes.
      sorry
  | virtualMutLoanExists =>
      -- TODO(exadt-w3): as for `mutLoanExists`.
      sorry
  | fakeMutLoanExists =>
      -- TODO(exadt-w3): as for `mutLoanExists`.
      sorry
  | resBorrowExists =>
      -- TODO(exadt-w3): as for `mutLoanExists` (`ρ^? ≤ α'^?`).
      sorry
  | cyclicResBorrowExists =>
      -- TODO(exadt-w3): as for `mutBorrowExists` (mode `cross(Γ, m, β'^?)`).
      sorry
  | resLoanExists =>
      -- TODO(exadt-w3): as for `mutBorrowExists` (mode `cross(Γ, m, α'^?)`).
      sorry
  | cyclicResLoanExists =>
      -- TODO(exadt-w3): as for `mutLoanExists`.
      sorry
  | adtView =>
      -- TODO(exadt-w3): SharedSubtype-Adt-View: the existential lifetimes are
      -- instantiated with `ρ^?`, which ending lifetimes maps to `end_Ξ(ρ^?)`; needs
      -- `TypeDecl.fieldTypes_endLifetimes` at `existsArgs n ρ^?`.
      sorry
  | adt hv hτ hd hlenα hlenτV hcompat hm hη hηρ hfieldTypes hlen hfields ih =>
      rename_i Γ₀ m₀ v₀ τ₀ T T_d n cons αs? τs αs' τs' τf vs ηs
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      have hwfS : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt)
          (τs'.map (BC.Value.sanitize []))).WellFormedL D Δ.toBC := by
        have h := BC.Value.WellFormedL.sanitize hD _ hwfτ.toL
        simpa only [BC.Value.sanitize, BC.LftVar.map_sanitize_ofOpt] using h
      simp only [BC.Value.sanitize, BC.LftVar.map_sanitize_ofOpt] at hend
      obtain ⟨αs'', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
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
            ((BC.Value.EndLifetimes.adt rfl rfl hlenαBC hαsBC hlenBC hendsBC).wellFormedL_compat
              hD (by
                refine ⟨fun α hα => ?_, BC.Values.LC_iff.mpr fun w hw => ?_⟩
                · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
                  exact BC.LftVar.LC_ofOpt [] a
                · obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
                  exact BC.Value.closedIn_sanitize w₀ []) (Δ := Δ.toBC)).1.mp hwfS
          obtain ⟨⟨T_d₀, hd₀, _, hlenTT⟩, hwfτsT⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, _, hlenTT'⟩, hwfτs'T⟩ := BC.Value.WellFormedL.adt_iff.mp hwfTgt'
          obtain rfl := hd.unique hd₁
          have hwfτs := (BC.Value.WellFormed.adt_iff.mp hwfτ).2.1
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          by_cases hηs : BC.endLftArgs Ξ (ηs.map some) = ηs.map some
          case neg =>
            -- TODO(exadt-w3): a hidden lifetime of the ADT value is ended by `Ξ`:
            -- `SharedSubtype-Adt` keeps the hidden list `η⃗` of the (ended) value,
            -- while the ended field types instantiate the existentials with `end_Ξ(η⃗)`.
            -- Needs the hidden lifetimes of the value to be live in `Ξ`.
            sorry
          have hsf := BC.TypeDecl.sanitize_fieldTypes hD hd n αs' τs' (ηs.map some)
          have hfe :=
            BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC) (n := n)
              (αs := αs') (γs := ηs.map some)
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
                  exact BC.Value.closedIn_sanitize w₀ [],
                fun w hw => by
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
                  have hj' : j < (τs'.map (BC.Value.sanitize [])).length := by omega
                  refine BC.Value.EndLifetimes.closed hD (hendsBC j hj') ?_
                  rw [getElem_map_san]
                  exact BC.Value.closedIn_sanitize _ []⟩
              (BC.AnnOk.of_ends hD hlenTT hlenBC
                (fun j hj => by
                  have hj' : j < τs'.length := by simpa using hj
                  have hw := hwfτs _ (List.getElem_mem hj')
                  rw [getElem_map_san, BC.Value.sanitize_of_LC _ [] hw.closed]
                  exact hw)
                hendsBC)
              hlenBC hendsBC rfl
          obtain ⟨hlenf, hendf⟩ := hfe
          refine .adt rfl rfl hd (by simpa [BC.endLftArgs] using hlenα)
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => ?_)
            hm hη (fun ρ' hm' l hl => by
              cases m₀ with
              | sharedExists ρ =>
                  simp only [BC.ExtSubtypeMode.endLft,
                    BC.ExtSubtypeMode.sharedExists.injEq] at hm'
                  subst hm'
                  exact hctx.lftLeLeft (hηρ ρ rfl l hl)
              | regular => cases hm'
              | fnptr => cases hm'
              | sharedStrict => cases hm') rfl ?_ ?_
          · have hc := ((hendsBC j (by simp only [List.length_map]; omega)).wellFormedL_compat
              hD (by rw [getElem_map_san]; exact BC.Value.closedIn_sanitize _ []) |>.2
                (hwfτsT _ (List.getElem_mem _)))
            rw [getElem_map_san] at hc
            exact (hcompτ j (by omega)).symm.trans ((hcompat j (by omega)).trans
              ((BC.Value.compat_sanitize (hwfτs _ (List.getElem_mem _)).closed []).trans hc))
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
            omega
          · intro k hk hk'
            have hk₀ : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by
              simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen hk' ⊢
              omega
            have hk₁ : k < (List.map (BC.Value.sanitize [])
                (T_d.fieldTypes n αs' τs' (ηs.map some))).length := by
              simpa only [List.length_map] using hk₀
            have he := end_getElem_eq hsf hk₁ (hendf k (by rw [← hsf]; exact hk₁))
            rw [getElem_map_san,
              List.getElem_of_eq (congrArg (T_d.fieldTypes n _ _) hηs)] at he
            exact ih k (by omega) hk₀ hctx
              (Values.BCWellFormed.get hwfv.2.2 k (by omega))
                (Values.WeakWellFormed.get (by simp only [Value.WeakWellFormed] at hwwv; exact hwwv.2.1)
                  (List.getElem?_eq_getElem (by omega)))
              (hendsυ k (by omega)) he
              (BC.TypeDecl.fieldTypes_wellFormed hD hd hwfτ k hk₀)
              (Values.AllValidLifetimes.get hvv.adt_vs k (by omega))
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hlenτV hcompat hlen hfields ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨αs', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      have hwfc := BC.Value.WellFormed.cons_iff.mp hwfτ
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
                ((BC.Value.compat_sanitize (hwfc.1 _ (List.getElem_mem _)).closed []).trans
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
                (hendsυ k (by grind))
                (endLifetimes_map_getElem _ (hendsμ k (by simp only [List.length_map]; grind)))
                (hwfc.2.2 _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv.adt_vs k (by grind)))
      | _ => simp only [reduceCtorEq] at *

/-- `SharedSubtypeVTB.endLifetimesCtx` under structural well-formedness of the
    BC type only: local closure is not preserved along the BC subtyping premises
    the induction crosses. -/
theorem SharedSubtypeVTB.endLifetimesCtxRec {U : List (Option Lifetime)} {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {m : BC.ExtSubtypeMode} {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVTB D Δ U Γ m v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVTB D Δ (U.map (BC.LftCtx.endLft Ξ)) Γ' (m.endLft Ξ) v' τ' :=
  hty.endLifetimesSan hD hctx hwfv hwwv hwfτ hendv (endSan_of_wf hwfτ hend) hvv

/-- LLBCα shared typing is preserved by target-context normalization
    in the runtime metadata and the observed BC type. -/
theorem SharedSubtypeVTB.endLifetimesCtx {U : List (Option Lifetime)} {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {m : BC.ExtSubtypeMode} {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVTB D Δ U Γ m v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVTB D Δ (U.map (BC.LftCtx.endLft Ξ)) Γ' (m.endLft Ξ) v' τ' :=
  hty.endLifetimesCtxRec hD hctx hwfv hwwv hwfτ hendv hend hvv

private theorem SharedSubtypeVTB.endLifetimes {U : List (Option Lifetime)} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed)
    {Alpha : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVTB D Δ U Γ m v τ)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D (Γ.killSet Alpha) v')
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVTB D Δ (U.map (BC.LftCtx.endLft (Γ.killSet Alpha))) (Γ.killSet Alpha)
      (m.endLft (Γ.killSet Alpha)) v' τ' :=
  hty.endLifetimesCtx hD SharedEndCtx.ofGroup hwfv hwwv hwfτ hendv hend hvv

end BorrowCheck.LLBCA

end
