/-
  The ordinary decrease of a cyclic representation (`CyclicRepr.OrdinaryBases`) across a
  write that changes one subvalue.
-/
module

public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A value read with a child is not a leaf. -/
private theorem Read.cons_child {x r : Value} {e : PathElem} {S : PathElems}
    (h : Read x (e :: S) r) : x.childAt e ≠ none := by
  obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
  rw [hc]
  exact Option.some_ne_none c

/-- A source read below or beside a write, or of a leaf above it. -/
private theorem Write.source_read_cases {v w old new x : Value} {P Q : PathElems}
    (hr : Read v P old) (hw : Write v P new w) (hq : Read v Q x)
    (hleaf : ∀ e, x.childAt e = none) :
    (∃ S, Q = P ++ S ∧ Read old S x) ∨ Read w Q x := by
  rcases Classical.em (P <+: Q) with ⟨S, rfl⟩ | h1
  · obtain ⟨mid, hmid, hrest⟩ := hq.split
    have hm := Read.det hmid hr
    subst hm
    exact .inl ⟨S, rfl, hrest⟩
  · rcases Classical.em (Q <+: P) with ⟨S, rfl⟩ | h2
    · obtain ⟨mid, hmid, hrest⟩ := hr.split
      have hm := Read.det hmid hq
      subst hm
      cases S with
      | nil => exact absurd ⟨[], by simp⟩ h1
      | cons e S => exact absurd (hleaf e) hrest.cons_child
    · exact .inr ((Write.read_disjoint_value hw ⟨h1, h2⟩).mpr hq)

/-- A write strictly below a folded value keeps its BC view. -/
private theorem Write.adt_folded_toBC {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {cs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {e : PathElem} {S : PathElems}
    {new d : Value} (hw : Write (.adt T n false αs τs cs ηs ζ φ) (e :: S) new d) :
    d.toBC = (Value.adt T n false αs τs cs ηs ζ φ).toBC := by
  cases hw with
  | fieldAdt hv hget hP hout hinner =>
      injection hv with h1 h2 h3 h4 h5 h6 h7 h8 h9
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9 hout
      cases αs with
      | none => simp only [Value.toBC]
      | some hd => obtain ⟨αs, θ₀⟩ := hd; simp only [Value.toBC]
  | base hP => cases hP
  | _ => simp_all

/-- **The ordinary decrease survives a write**: it holds between the old and the new value
    when it holds between the replaced subvalue and the written one. -/
theorem CyclicRepr.OrdinaryBases.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w old new : Value} {P : PathElems}
    (hr : Read v P old) (hw : Write v P new w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ old new) :
    CyclicRepr.OrdinaryBases D Δ Γ v w where
  cml hq := by
    rcases Write.source_read_cases hr hw hq (fun e => by simp [Value.childAt]) with
      ⟨S, rfl, hS⟩ | hq'
    · obtain ⟨σ, σs, hs, hle⟩ := hb.cml hS
      exact ⟨σ, σs, hw.readback.append hs, hle⟩
    · exact ⟨_, _, hq', .reflOld rfl⟩
  rb hq := by
    rcases Write.source_read_cases hr hw hq (fun e => by simp [Value.childAt]) with
      ⟨S, rfl, hS⟩ | hq'
    · obtain ⟨ts', hs, hle⟩ := hb.rb hS
      exact ⟨ts', hw.readback.append hs, hle⟩
    · exact ⟨_, hq', .reflOld rfl⟩
  crb hq := by
    rcases Write.source_read_cases hr hw hq (fun e => by simp [Value.childAt]) with
      ⟨S, rfl, hS⟩ | hq'
    · obtain ⟨p', ts', hs, hle⟩ := hb.crb hS
      exact ⟨p', ts', hw.readback.append hs, hle⟩
    · exact ⟨_, _, hq', .reflOld rfl⟩
  adt hq hd := by
    rcases Write.read_cases hw hd with ⟨-, hd₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, rfl, hne, old', hold, hw'⟩
    · have he := Read.det hd₀ hq
      subst he
      exact .reflOld rfl
    · obtain ⟨mid, hmid, hrest⟩ := hq.split
      have hm := Read.det hmid hr
      subst hm
      exact hb.adt hrest hS
    · have he := Read.det hold hq
      subst he
      cases S with
      | nil => exact absurd rfl hne
      | cons e S => exact (Write.adt_folded_toBC hw').symm ▸ .reflOld rfl

/-- The ordinary decrease between two shared borrows: nothing to check. -/
theorem CyclicRepr.OrdinaryBases.shrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime} :
    CyclicRepr.OrdinaryBases D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ) (.shrBorrow ℓ α₀ τ₀ α τ') where
  cml hq := by
    cases hq with
    | base hP he => simp_all
    | _ => simp_all
  rb hq := by
    cases hq with
    | base hP he => simp_all
    | _ => simp_all
  crb hq := by
    cases hq with
    | base hP he => simp_all
    | _ => simp_all
  adt hq := by
    cases hq with
    | base hP he => simp_all
    | _ => simp_all

private theorem latestFuture_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {new old : BC.Ty} (suffix : List BC.Ty) (hs : BC.Subtype D Δ Γ ∅ new old) :
    BC.Subtype D Δ Γ ∅ (latestFuture new suffix) (latestFuture old suffix) := by
  cases suffix with
  | nil => exact hs
  | cons τ τs => exact .reflOld rfl

/-- The ordinary decrease of a cyclic reserved borrow whose base decreases ordinarily. -/
theorem CyclicRepr.OrdinaryBases.cyclicResBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet} {b₀ : Lifetime} {β : Option Lifetime}
    {f₀ f new old : BC.Ty} {suffix : List BC.Ty}
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old) :
    CyclicRepr.OrdinaryBases D Δ Γ (.cyclicResBorrow ℓ Α_c b₀ β f₀ f old suffix)
      (.cyclicResBorrow ℓ Α_c b₀ β f₀ f new suffix) where
  cml := by
    intro P vis ℓ' Α' α τ_f τs hq
    cases P with
    | nil => cases hq.det (.base rfl rfl)
    | cons e P => exact absurd (Read.cons_child hq) (by simp [Value.childAt])
  rb := by
    intro P res ℓ' α₀ α p ts β₀ β' f₀' f' hq
    cases P with
    | nil => cases hq.det (.base rfl rfl)
    | cons e P => exact absurd (Read.cons_child hq) (by simp [Value.childAt])
  crb := by
    intro P ℓ' Α' β₀ β' f₀' f' p ts hq
    cases P with
    | nil =>
        cases hq.det (.base rfl rfl)
        exact ⟨new, suffix, .base rfl rfl, latestFuture_subtype suffix hs⟩
    | cons e P => exact absurd (Read.cons_child hq) (by simp [Value.childAt])
  adt := by
    intro P T n αs τs cs d ηs ζ φ hq hd
    cases P with
    | nil => cases hq.det (.base rfl rfl)
    | cons e P => exact absurd (Read.cons_child hq) (by simp [Value.childAt])

end BorrowCheck.LLBCA

end
