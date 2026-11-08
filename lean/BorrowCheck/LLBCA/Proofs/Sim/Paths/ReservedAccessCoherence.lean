module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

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

/-- Re-wrapping a shared view of the child with the unchanged promise uses
    SharedSubtype-MutableBorrow, which asks the promise `well_formed`. -/
theorem AccessCoherent.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {p c : Value}
    (h : AccessCoherent D Δ Γ (.mutBorrow (some a) p c))
    (hl : (Value.mutBorrow (some a) p c).AllValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi α p' c' f hlσ hs ha hα
  exact h (σ := .mutBorrow (some a) p σ) (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hlσ⟩)
    (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl) hs.of_empty_alpha)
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
    (.resLoan (α := some _) (α' := some _) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        hs.of_empty_alpha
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
    (.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
      (coherent_shared_set hi hs))
    (.fieldCons (f := i) rfl (by simp [hi]) rfl rfl ha) hα

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private theorem no_live_reserved_empty_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {V : Finset LoanId} {v : Value} {ρ : Path}
    (hV : V ⊆ Ω.loanSet) (hr : EnvRead Ω ρ v) (hz : Env.ZeroReach Ω V v)
    {α : Lifetime} {p c f : BC.Value} (hα : BC.LftLive Γ α)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some α) p c none f))
    (htc : (BC.Value.resLoan (some α) p c none f).Closed) : False := by
  have hw := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr
  have hv := hval hr
  have htW := SharedSubtypeVT.wellFormedWF hwf.declsWf hw hs
  cases hs with
  | resLoan he ha hb hp hc hm hs =>
      subst v
      rcases hs.resLoan_initial_cases (hs.wf_bwd hwf.declsWf htW)
          (BC.Value.WellFormed.resLoan_iff.mp htW).2.2.1 hα hwf.declsWf with ⟨hd, hrest⟩ | ⟨hd,
              hrest⟩
      · exact (hd.leDead hb).not_live hv.2.2.1
      · exact (hd.leDead hb).not_live hv.2.2.1
  | mutLoan he hl hm hs | virtualMutLoan he hl hm hs | cyclicResLoan he hl hm hs =>
      subst v
      exact ((hs.live_reserved_mutLoan_dead (b := none) hα hwf.declsWf).leDead hl).not_live hv.1
  | resBorrow he ha hb hm hf hs =>
      exact hs.resBorrow_not_live_resLoan hwf.declsWf (b := none) hα
  | activatedResLoan he htarget hd hp hc hi =>
      injection htarget with hα'
      rw [BC.LftVar.some_free_eq_monadLift] at hα'
      subst hα'
      exact hd.not_live hα
  | resLoanDeadRight htarget hd hp hf hi =>
      injection htarget with hα'
      rw [BC.LftVar.some_free_eq_monadLift] at hα'
      subst hα'
      exact hd.not_live hα
  | virtualMutLoanSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.virtualMutLoan rfl rfl (.base rfl rfl)) rfl) hα hi htc
  | fakeMutLoanSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hα hi htc
  | botEnter he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.bot rfl rfl (.base rfl rfl)))
        (hz.elem (.bot rfl rfl (.base rfl rfl)) rfl) hα hi htc
  | shrLoanLeft he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.shrLoan rfl rfl (.base rfl rfl)) rfl) hα hi htc
  | activatedResLoanSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hα hi htc
  | activatedResBorrowSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hz.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) hα hi htc
  | @cyclicMutLoan Γ v target vis ℓ Α_c a β future view suffix he hm hs =>
      subst v
      obtain ⟨π_b, b, promise₀, promise, current₀, current, child, hborrow, htyped⟩ := hwf.cmlToCmb_le hcl hr
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hread
      have hbaseView :=
        ((hw.2.2.1.mem_subtype hm).mono hcl).toSharedRec
      have htarget : BC.SharedSubtype D Δ.toBC Γ view (.resLoan (some α) p c none f) :=
        .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) hs
      have hchildTarget := BC.SubtypeM.transRule (htyped.toSharedRec)
        (.transRule hbaseView htarget)
      have hview := SharedSubtypeVT.trans hwf.declsWf hchild
        ((hchild.shared_toBC hwf.declsWf).mono
          hcl) hchildTarget
      have hid : (Value.cyclicMutLoan vis ℓ Α_c a future suffix).toMutOrCyclicLoan = some ℓ := rfl
      have hnot := hz.not_mem hacyc hid
      have hmem : ℓ ∈ Ω.loanSet := hr.loanSet_subset
        (by simpa [Value.loanSet] using Value.toMutOrCyclicLoan_mem_loans hid)
      have hdecr := Env.ZeroReach.card_lt hV hmem hnot
      exact no_live_reserved_empty_future hwf hcl hval hacyc
        (Env.ZeroReach.insert_subset hV hr hid) hread (hz.jump hborrow rfl hid) hα hview htc
  | lit he ht => simp only [reduceCtorEq] at ht
  | symbolicElim he ht | symbolicSubtype he ht
  | ifThenElseTrue he ht | ifThenElseFalse he ht => cases ht
  | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | pinnedMutBorrow he ht | deadMutBorrow he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
  | cyclicResBorrow he ht | activatedResBorrow he ht | box he ht | tuple he ht
  | botBot he ht | adt he ht | cons he ht => cases ht
  | folded he hne hs =>
    subst v
    obtain ⟨a₀, t₀, rfl⟩ :=
      (Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr).pinnedHeader_adt
    rcases hs.live_reserved_source (β := none) hwf.declsWf hα with
      ⟨_, _, _, _, _, hsrc⟩ | ⟨_, _, hsrc⟩ | ⟨_, _, hsrc⟩
    · cases hsrc
    · cases hsrc
    · cases hsrc
  | resBorrowRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
  | fnPtr he ht => cases ht
termination_by (Ω.loanSet.card - V.card, sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    first
    | apply Prod.Lex.left
      assumption
    | apply Prod.Lex.right
      omega

theorem Env.WellFormedAndLive.no_live_reserved_empty_future_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {α : Lifetime} {p c f : BC.Value}
    (hr : EnvRead Ω ρ v) (hα : BC.LftLive Γ α)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some α) p c none f)) : False :=
  BorrowCheck.LLBCA.no_live_reserved_empty_future hwf hcl hval hacyc (Finset.empty_subset _) hr
    .empty hα hs
    (hs.closed hwf.declsWf (Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr))

/-- `Env.WellFormedAndLive.no_live_reserved_empty_future_le` through `Env.wfCtx_le_self`. -/
theorem Env.WellFormedAndLive.no_live_reserved_empty_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {α : Lifetime} {p c f : BC.Value}
    (hr : EnvRead Ω ρ v) (hα : BC.LftLive Γ α)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some α) p c none f)) : False :=
  hwf.no_live_reserved_empty_future_le (Env.wfCtx_le_self Γ Ω) hval hacyc hr hα hs

/-- Access coherence of a shared view of a value of `Ω`, in a context `Γ` where every value read
    in `Ω` is valid and that `Env.wfCtx Γ Ω` derives. -/
theorem Env.WellFormedAndLive.accessCoherent_of_valid_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Value}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ Γ v source) :
    BC.AccessCoherent D Δ.toBC Γ source := by
  intro σ P Pi α p c f hl hview ha hα
  have hv := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr
  have hs' := SharedSubtypeVT.trans hwf.declsWf hv hs hview
  obtain ⟨out, π, hp, ht, hout⟩ := placeEval_shared_subtype_of_valid_le hwf hcl hval hacyc ha
    (.immut rfl rfl) v hs' ρ ρ hl hr
  obtain ⟨π', hr'⟩ := hp.envRead_output hr
  exact hwf.no_live_reserved_empty_future_le hcl hval hacyc hr' hα ht

/-- Access coherence of a shared view of a value of `Ω`, in a context `Γ` where every value read
    in `Ω` is valid (`Env.WellFormedAndLive.accessCoherent_of_valid_le` through
    `Env.wfCtx_le_self`). -/
theorem Env.WellFormedAndLive.accessCoherent_of_valid
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Value}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ Γ v source) :
    BC.AccessCoherent D Δ.toBC Γ source :=
  hwf.accessCoherent_of_valid_le (Env.wfCtx_le_self Γ Ω) hval hacyc hr hs

/-- `accessCoherent_of_valid` in `Γ ∪ {hidden(Ω), ∅}`, where every value of `Ω` is valid. -/
theorem Env.WellFormedAndLive.accessCoherent_hidden
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Value}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ (Γ.extend Ω.hidden []) v source) :
    BC.AccessCoherent D Δ.toBC (Γ.extend Ω.hidden []) source :=
  (hwf.extend_hidden hX).accessCoherent_of_valid (fun h => hwf.allLive_read h) hacyc hr hs

/-- `accessCoherent_of_valid` in `Env.wfCtx Γ Ω`, where every value of `Ω` is valid. -/
theorem Env.WellFormedAndLive.accessCoherent_wfCtx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Value}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ (Env.wfCtx Γ Ω) v source) :
    BC.AccessCoherent D Δ.toBC (Env.wfCtx Γ Ω) source :=
  (hwf.wfCtx_self hX).accessCoherent_of_valid_le
    (by rw [Env.wfCtx_idem]; exact BC.Ctx.Le.refl _) (fun h => hwf.allLive_read_wfCtx h)
    hacyc hr hs

end BorrowCheck.LLBCA

end
