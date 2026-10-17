module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

def AccessCoherent (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source : Value) : Prop :=
  ∀ {σ : Value} {P : Projs} {Pi : PathElems} {α : Lifetime} {p c f : Value},
    σ.AllValidLifetimes Γ → SharedSubtype D Δ Γ source σ →
    Access Γ σ P .immut (.resLoan (some α) p c none f) Pi → LftLive Γ α → False

theorem AccessCoherent.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : AccessCoherent D Δ Γ source) (hs : SharedSubtype D Δ Γ source target) :
    AccessCoherent D Δ Γ target := by
  intro σ P Pi α p c f hl hview ha hα
  exact h hl (.transRule hs hview) ha hα



theorem AccessCoherent.resLoan_empty_observer
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {p c f : Value}
    (h : AccessCoherent D Δ Γ (.resLoan α p c none f))
    (hl : (Value.resLoan α p c none f).AllValidLifetimes Γ) : α = none := by
  cases α with
  | none => rfl
  | some α =>
      exact (h hl (.refl rfl) (.base rfl rfl rfl) (BC.LftLiveOptV_free.mp hl.unfoldStep.1)).elim

/-- `AccessCoherent.resLoan_empty_observer` for a locally closed `Option LftVar` lifetime. -/
theorem AccessCoherent.resLoan_empty_observer_var
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option LftVar} {p c f : Value}
    (h : AccessCoherent D Δ Γ (.resLoan α p c none f))
    (hl : (Value.resLoan α p c none f).AllValidLifetimes Γ) (hlc : LftVar.ClosedIn [] α) :
    α = none := by
  rcases α with _ | ⟨a⟩ | b
  · rfl
  · exact (h hl (.refl rfl) (.base rfl rfl rfl) (BC.LftLiveOptV_free.mp hl.unfoldStep.1)).elim
  · exact (LftVar.LC_nil_iff.mp hlc b rfl).elim

theorem AccessCoherent.box {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {c : Value}
    (h : AccessCoherent D Δ Γ (.box c)) : AccessCoherent D Δ Γ c := by
  intro σ P Pi α p c' f hl hs ha hα
  exact h (σ := .box σ) (BC.Value.AllValidLifetimes.ofUnfoldStep hl) (.box rfl rfl hs) (.derefBox rfl rfl rfl ha) hα

theorem AccessCoherent.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {p c : Value}
    (h : AccessCoherent D Δ Γ (.mutBorrow (some a) p c))
    (hl : (Value.mutBorrow (some a) p c).AllValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi α p' c' f hlσ hs ha hα
  exact h (σ := .mutBorrow (some a) p σ) (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hlσ⟩)
    (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl) hs)
    (.derefMutBorrow rfl rfl rfl (.inr (.inl rfl)) ha) hα

theorem AccessCoherent.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {c : Value}
    (h : AccessCoherent D Δ Γ (.shrBorrow (some a) c))
    (hl : (Value.shrBorrow (some a) c).AllValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi α p c' f hlσ hs ha hα
  exact h (σ := .shrBorrow (some a) σ) (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hlσ⟩) (.shrBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) hs)
    (.derefSharedBorrow rfl rfl rfl (.inl rfl) ha) hα

theorem AccessCoherent.resLoan_current {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {β : Option Lifetime} {p c f : Value}
    (h : AccessCoherent D Δ Γ (.resLoan (some a) p c ↑β f))
    (hl : (Value.resLoan (some a) p c ↑β f).AllValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi α p' c' f' hlσ hs ha hα
  exact h (σ := .resLoan (some a) p σ ↑β f) (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hl.unfoldStep.2.2.1, hlσ, hl.unfoldStep.2.2.2.2⟩)
    (.resLoan (α := some _) (α' := some _) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hs
      (.refl rfl))
    (.enterReservedLoan (α := some _) rfl (BC.LftLiveOptV_free.mp hl.unfoldStep.1)
      (.inr (.inl rfl)) rfl rfl ha) hα

private theorem coherent_live_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : Values.AllValidLifetimes Γ vs) (hv : v.AllValidLifetimes Γ) (i : Nat) :
    Values.AllValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨hv, h.unfoldStep.2⟩)
      | succ i => exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, ih h.unfoldStep.2 i⟩)

private theorem coherent_shared_set {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {i : Nat} {v : Value} (hi : i < vs.length)
    (h : SharedSubtype D Δ Γ vs[i] v) :
    ∀ j (hj : j < vs.length),
      SharedSubtype D Δ Γ vs[j] ((vs.set i v)[j]'(by simpa using hj)) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simpa only [List.getElem_set_self] using h
  · simp only [List.getElem_set, if_neg (Ne.symm he)]
    exact .refl rfl

theorem AccessCoherent.tuple_field {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {i : Nat} (hi : i < vs.length)
    (h : AccessCoherent D Δ Γ (.tuple vs)) (hl : Values.AllValidLifetimes Γ vs) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi α p c f hlσ hs ha hα
  exact h (σ := .tuple (vs.set i σ))
    (BC.Value.AllValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (.tuple rfl rfl (by simp) (coherent_shared_set hi hs))
    (.fieldTuple (i := i) rfl (by simp [hi]) rfl rfl ha) hα

theorem AccessCoherent.cons_field {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {args vs : List Value} {i : Nat} (hi : i < vs.length)
    (h : AccessCoherent D Δ Γ (.cons T n args vs)) (hl : Values.AllValidLifetimes Γ vs) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi α p c f hlσ hs ha hα
  exact h (σ := .cons T n args (vs.set i σ))
    (BC.Value.AllValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) (coherent_shared_set hi hs))
    (.fieldCons (f := i) rfl (by simp [hi]) rfl rfl ha) hα

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private theorem no_live_reserved_empty_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {V : Finset LoanId} {v : Value} {ρ : Path}
    (hV : V ⊆ Ω.loanSet) (hr : EnvRead Ω ρ v) (hz : Env.ZeroReach Ω V v)
    {α : Lifetime} {p c f : BC.Value} (hα : BC.LftLive Γ α)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some α) p c none f)) : False := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

theorem Env.WellFormedAndLive.no_live_reserved_empty_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {α : Lifetime} {p c f : BC.Value}
    (hr : EnvRead Ω ρ v) (hα : BC.LftLive Γ α)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some α) p c none f)) : False :=
  BorrowCheck.LLBCA.no_live_reserved_empty_future hwf hacyc (Finset.empty_subset _) hr .empty hα hs

theorem Env.WellFormedAndLive.accessCoherent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Value}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ Γ v source) :
    BC.AccessCoherent D Δ.toBC Γ source := by
  intro σ P Pi α p c f hl hview ha hα
  have hv := Env.wellFormed_read_at hwf.bindingsWf hr
  have hs' := SharedSubtypeVT.trans hwf.declsWf hv hs hview
  obtain ⟨out, π, hp, ht, hout⟩ := placeEval_shared_subtype hwf hacyc ha (.immut rfl rfl)
    v hs' P rfl σ rfl ρ ρ (hwf.allLive_of_envRead hr) hl hr
  obtain ⟨π', hr'⟩ := hp.envRead_output hr
  exact hwf.no_live_reserved_empty_future hacyc hr' hα ht

end BorrowCheck.LLBCA

end
