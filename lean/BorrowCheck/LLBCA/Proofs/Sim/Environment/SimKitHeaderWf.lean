module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitBase
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.BotRegion
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Well-formedness of BC headers (proof layer)

`reports/bc3-w2-ki-reorg.md`. Proof-only. The current view `C` of a BC header `&β mut (P | C)`
(`Env.BCHeaderAt`) of a well-formed environment is a well-formed, closed BC type: a visible header
is the BC view of a well-formed value, a folded one is read structurally in the instantiated field
type of a well-formed fold. This is what the BC subtyping transports (`BC.Subtype.expandRec`,
`BC.Subtype.addLive`) ask of the left type. -/

/-- The current view of a BC header is well formed and closed. -/
theorem Env.BCHeaderAt.left_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {β : Option Lifetime} {P C : BC.Value} (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (hh : Ω.BCHeaderAt D π β P C) : C.WellFormedL D Δ.toBC ∧ C.Closed := by
  cases hh with
  | visible _ hread hv =>
      obtain ⟨_, hwv⟩ := hw.toWellFormed.wellFormed_read_hctx hread
      have hwl := Value.WellFormed.toBC hwv
      have hcl := (hwv.weak hw.declsWf).toBC_closed
      rw [hv] at hwl hcl
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hwl
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hcl
      exact ⟨hwl.2.2, hcl.2.2⟩
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hrf hk hvR hT hτf hst =>
      obtain ⟨_, hwv⟩ := hw.toWellFormed.wellFormed_read_hctx hrf
      obtain ⟨T_d', hd', -, -, hlenτ, -, -, -, -, -, -, -, hτwf⟩ := hwv
      obtain rfl := hT.unique hd'
      obtain ⟨hkf, hτk⟩ := List.getElem?_eq_some_iff.mp hτf
      have hwτ : τf.WellFormed D Δ.toBC := hτk ▸
        BC.TypeDecl.fieldTypes_wellFormed_of_args hw.declsWf hT hlenτ.symm hτwf k hkf
      have hwm := hst.wellFormed hwτ
      simp only [BC.Value.WellFormed.mutBorrow_iff] at hwm
      exact ⟨hwm.2.2.1.toL, hwm.2.2.1.closed _⟩

end BorrowCheck.LLBCA

end
