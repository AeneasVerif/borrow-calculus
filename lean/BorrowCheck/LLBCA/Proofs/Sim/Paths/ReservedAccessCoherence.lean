module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate

@[expose] public section

namespace BorrowCheck.BC

/-- The leaves that no accessible shared view of an environment value has: a reserved loan
    whose observer is live and whose reservation is empty, and a set of variants without any
    variant. Proof-only. -/
def Ty.ForbiddenAccessLeaf (Γ : LftCtx) (leaf : Ty) : Prop :=
  (∃ (α : Lifetime) (p c f : Ty), leaf = .resLoan (some α) p c none f ∧ LftLive Γ α) ∨
    ∃ (T : String) (τs : List Ty) (V : List (Option (List Ty))),
      leaf = .variants T τs V ∧ ∀ n, Variants.lookup V n = none

def AccessCoherent (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source : Ty) : Prop :=
  ∀ {σ : Ty} {P : Projs} {Pi : PathElems} {leaf : Ty},
    σ.ValidLifetimes Γ → SharedSubtype D Δ Γ source σ →
    Ty.PlaceProj Γ σ P .immut leaf Pi → leaf.ForbiddenAccessLeaf Γ → False

theorem AccessCoherent.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (h : AccessCoherent D Δ Γ source) (hs : SharedSubtype D Δ Γ source target) :
    AccessCoherent D Δ Γ target := by
  intro σ P Pi leaf hl hview ha hleaf
  exact h hl (SubtypeM.trans hs hview) ha hleaf

/-- A set of variants without any variant has valid lifetimes in every context. -/
theorem Ty.ValidLifetimes.emptyVariants {Γ : LftCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (hV : ∀ n, Variants.lookup V n = none) :
    (Ty.variants T τs V).ValidLifetimes Γ := by
  refine Ty.ValidLifetimes_variants.mpr fun υs hm => ?_
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
  have h := hV n
  simp only [Variants.lookup, hn, Option.join_some, reduceCtorEq] at h

/-- An access-coherent type has no shared view that is an empty set of variants. -/
theorem AccessCoherent.noEmptyView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty}
    (h : AccessCoherent D Δ Γ source) : NoEmptyView D Δ Γ source :=
  fun T τs V hV hs =>
    h (Ty.ValidLifetimes.emptyVariants hV) hs (.baseOld rfl rfl rfl) (.inr ⟨T, τs, V, rfl, hV⟩)

/-- An access-coherent set of variants with valid lifetimes has a variant. -/
theorem AccessCoherent.variants_nonempty {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : AccessCoherent D Δ Γ (.variants T τs V)) (hl : (Ty.variants T τs V).ValidLifetimes Γ) :
    ¬ ∀ n, Variants.lookup V n = none :=
  fun hV => h hl .refl (.baseOld rfl rfl rfl) (.inr ⟨T, τs, V, rfl, hV⟩)

theorem AccessCoherent.resLoan_empty_observer
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {p c f : Ty}
    (h : AccessCoherent D Δ Γ (.resLoan α p c none f))
    (hl : (Ty.resLoan α p c none f).ValidLifetimes Γ) : α = none := by
  cases α with
  | none => rfl
  | some α =>
      exact (h hl (.refl) (.baseOld rfl rfl rfl)
        (.inl ⟨α, p, c, f, rfl, BC.LftValidV_free.mp hl.unfoldStep.1⟩)).elim

/-- `AccessCoherent.resLoan_empty_observer` for a locally closed `Option LftVar` lifetime. -/
theorem AccessCoherent.resLoan_empty_observer_var
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option LftVar} {p c f : Ty}
    (h : AccessCoherent D Δ Γ (.resLoan α p c none f))
    (hl : (Ty.resLoan α p c none f).ValidLifetimes Γ) (hlc : LftVar.ClosedIn [] α) :
    α = none := by
  rcases α with _ | ⟨a⟩ | b
  · rfl
  · exact (h hl (.refl) (.baseOld rfl rfl rfl)
      (.inl ⟨a, p, c, f, rfl, BC.LftValidV_free.mp hl.unfoldStep.1⟩)).elim
  · exact (LftVar.LC_nil_iff.mp hlc b rfl).elim

theorem AccessCoherent.box {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {c : Ty}
    (h : AccessCoherent D Δ Γ (.box c)) : AccessCoherent D Δ Γ c := by
  intro σ P Pi leaf hl hs ha hleaf
  exact h (σ := .box σ) (BC.Ty.ValidLifetimes.ofUnfoldStep hl) (.box rfl rfl hs) (.derefBox rfl rfl
      rfl ha) hleaf

/-- Re-wrapping a shared view of the child with the unchanged promise uses
    SharedSubtype-MutableBorrow, which asks the promise `well_formed`. -/
theorem AccessCoherent.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {p c : Ty}
    (h : AccessCoherent D Δ Γ (.mutBorrow (some a) p c))
    (hl : (Ty.mutBorrow (some a) p c).ValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .mutBorrow (some a) p σ) (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hlσ⟩)
    (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl) (.refl) hs.of_empty_alpha)
    (.derefMutBorrowOld rfl rfl rfl (.inr (.inl rfl)) ha) hleaf

theorem AccessCoherent.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {c : Ty}
    (h : AccessCoherent D Δ Γ (.shrBorrow (some a) c))
    (hl : (Ty.shrBorrow (some a) c).ValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .shrBorrow (some a) σ) (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hlσ⟩) (.shrBorrow (α := some _) (β := some _) rfl rfl (.refl) hs)
    (.derefShrBorrowOld rfl rfl rfl (.inl rfl) ha) hleaf

theorem AccessCoherent.resLoan_current {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {β : Option Lifetime} {p c f : Ty}
    (h : AccessCoherent D Δ Γ (.resLoan (some a) p c ↑β f))
    (hl : (Ty.resLoan (some a) p c ↑β f).ValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .resLoan (some a) p σ ↑β f) (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hl.unfoldStep.2.2.1, hlσ, hl.unfoldStep.2.2.2.2⟩)
    (.resLoan (α := some _) (α' := some _) rfl rfl (.refl) (.refl) (.refl)
        hs.of_empty_alpha
      (.refl))
    (.enterResLoanOld (α := some _) rfl (BC.LftValidV_free.mp hl.unfoldStep.1)
      (.inr (.inl rfl)) rfl rfl ha) hleaf

private theorem coherent_live_set {Γ : LftCtx} {vs : List Ty} {v : Ty}
    (h : Tys.ValidLifetimes Γ vs) (hv : v.ValidLifetimes Γ) (i : Nat) :
    Tys.ValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨hv, h.unfoldStep.2⟩)
      | succ i => exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, ih h.unfoldStep.2 i⟩)

private theorem coherent_shared_set {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Ty} {i : Nat} {v : Ty} (hi : i < vs.length)
    (h : SharedSubtype D Δ Γ vs[i] v) :
    ∀ j (hj : j < vs.length),
      SharedSubtype D Δ Γ vs[j] ((vs.set i v)[j]'(by simpa using hj)) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simpa only [List.getElem_set_self] using h
  · simp only [List.getElem_set, if_neg (Ne.symm he)]
    exact .refl

theorem AccessCoherent.tuple_field {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Ty} {i : Nat} (hi : i < vs.length)
    (h : AccessCoherent D Δ Γ (.tuple vs)) (hl : Tys.ValidLifetimes Γ vs) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .tuple (vs.set i σ))
    (BC.Ty.ValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (.tuple rfl rfl (by simp) (coherent_shared_set hi hs))
    (.fieldTupleOld (i := i) rfl (by simp [hi]) rfl rfl ha) hleaf

theorem AccessCoherent.cons_field {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {args vs : List Ty} {i : Nat} (hi : i < vs.length)
    (h : AccessCoherent D Δ Γ (.cons T n args vs)) (hl : Tys.ValidLifetimes Γ vs) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .cons T n args (vs.set i σ))
    (BC.Ty.ValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (.cons rfl rfl rfl (fun _ _ => .refl) (by simp)
      (coherent_shared_set hi hs))
    (.fieldConsOld (f := i) rfl (by simp [hi]) rfl rfl ha) hleaf

/-! Target-side combinators: the re-wrapping view is built from the lifetimes, promises and
    sibling fields of a valid target view, so the source itself need not have valid
    lifetimes. -/

/-- `AccessCoherent.mutBorrow` at the lifetime and promise of a valid mutable-borrow view. -/
theorem AccessCoherent.mutBorrow_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Option Lifetime} {b : Lifetime} {p q c t : Ty}
    (h : AccessCoherent D Δ Γ (.mutBorrow a p c)) (hge : LftGe Γ a (some b))
    (hp : SharedSubtype D Δ Γ q p) (hl : (Ty.mutBorrow (some b) q t).ValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .mutBorrow (some b) q σ)
    (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hlσ⟩)
    (.mutBorrow rfl rfl hge hp hs.of_empty_alpha)
    (.derefMutBorrowOld rfl rfl rfl (.inr (.inl rfl)) ha) hleaf

/-- `AccessCoherent.shrBorrow` at the lifetime of a valid shared-borrow view. -/
theorem AccessCoherent.shrBorrow_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Option Lifetime} {b : Lifetime} {c t : Ty}
    (h : AccessCoherent D Δ Γ (.shrBorrow a c)) (hge : LftGe Γ a (some b))
    (hl : (Ty.shrBorrow (some b) t).ValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .shrBorrow (some b) σ)
    (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hlσ⟩)
    (.shrBorrow rfl rfl hge hs)
    (.derefShrBorrowOld rfl rfl rfl (.inl rfl) ha) hleaf

/-- The current of a reserved borrow whose reservation lifetime is dead: after activation it
    is the current of a mutable borrow whose lifetime and future are valid. -/
theorem AccessCoherent.resBorrow_current {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source c f t : Ty} {α : Option Lifetime} {b : Lifetime}
    (h : AccessCoherent D Δ Γ source) (hα : LftDead Γ α)
    (hl : (Ty.mutBorrow (some b) f t).ValidLifetimes Γ)
    (hrebuild : ∀ p', SharedSubtype D Δ Γ c p' →
      SharedSubtype D Δ Γ source (.resBorrow α p' (some b) f)) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi leaf hlσ hs ha hleaf
  exact h (σ := .mutBorrow (some b) f σ)
    (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hlσ⟩)
    (SubtypeM.trans (hrebuild σ hs)
      (.resBorrowActivate (α := α) (β := some b) rfl rfl (by decide) hα))
    (.derefMutBorrowOld rfl rfl rfl (.inr (.inl rfl)) ha) hleaf

/-- `AccessCoherent.tuple_field` with the sibling fields of a valid tuple view. -/
theorem AccessCoherent.tuple_field_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Ty} {i : Nat} (hi : i < vs.length) (hlen : vs.length = ws.length)
    (h : AccessCoherent D Δ Γ (.tuple vs))
    (hf : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] (ws[j]'(by omega)))
    (hl : Tys.ValidLifetimes Γ ws) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi leaf hlσ hs ha hleaf
  refine h (σ := .tuple (ws.set i σ))
    (BC.Ty.ValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (.tuple rfl rfl (by simpa using hlen) ?_)
    (.fieldTupleOld (i := i) rfl (by simp [← hlen, hi]) rfl rfl ha) hleaf
  intro j hj
  by_cases he : j = i
  · subst j
    simpa only [List.getElem_set_self] using hs
  · simpa only [List.getElem_set, if_neg (Ne.symm he)] using hf j hj

/-- A field of a constructor view of an access-coherent type, re-wrapped with the sibling
    fields of a valid constructor view below the same source fields. -/
theorem AccessCoherent.cons_field_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source : Ty} {T : String} {n : Nat} {args : List Ty} {vs ws : List Ty} {i : Nat}
    (hi : i < vs.length) (hlen : vs.length = ws.length)
    (h : AccessCoherent D Δ Γ source)
    (hrebuild : ∀ newFields (hlen' : vs.length = newFields.length),
      (∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] newFields[j]) →
      SharedSubtype D Δ Γ source (.cons T n args newFields))
    (hf : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] (ws[j]'(by omega)))
    (hl : Tys.ValidLifetimes Γ ws) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi leaf hlσ hs ha hleaf
  refine h (σ := .cons T n args (ws.set i σ))
    (BC.Ty.ValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (hrebuild _ (by simpa using hlen) ?_)
    (.fieldConsOld (f := i) rfl (by simp [← hlen, hi]) rfl rfl ha) hleaf
  intro j hj
  by_cases he : j = i
  · subst j
    simpa only [List.getElem_set_self] using hs
  · simpa only [List.getElem_set, if_neg (Ne.symm he)] using hf j hj

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private theorem no_live_reserved_empty_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {V : Finset LoanId} {v : Value} {ρ : Path}
    (hV : V ⊆ Ω.loanSet) (hr : EnvRead Ω ρ v) (hz : Env.ZeroReach Ω V v)
    {α : Lifetime} {p c f : BC.Ty} (hα : BC.LftLive Γ α)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some α) p c none f))
    (htc : (BC.Ty.resLoan (some α) p c none f).Closed) : False := by
  have hw := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr
  have hv := hval hr
  have htW := SharedSubtypeVT.wellFormedWF hwf.declsWf hw hs
  cases hs with
  | resLoan he ha hb hp hc hm hs =>
      subst v
      rcases hs.resLoan_initial_cases (hs.wf_bwd hwf.declsWf htW)
          (BC.Ty.WellFormed.resLoan_iff.mp htW).2.2.1 hα hwf.declsWf with ⟨hd, hrest⟩ | ⟨hd,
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
  | deadMutBorrowEnter he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (hz.elem (.deadMutBorrow rfl rfl (.base rfl rfl)) rfl) hα hi htc
  | deadShrBorrowEnter he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hcl hval hacyc hV
        (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hz.elem (.deadShrBorrow rfl rfl (.base rfl rfl)) rfl) hα hi htc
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
        BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) hs
      have hchildTarget := BC.SubtypeM.trans (htyped.toSharedRec)
        (BC.SubtypeM.trans hbaseView htarget)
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
  | botBot he ht | adt he ht | cons he ht | variants he ht
  | consVariants he ht | variantsAdt he ht | variantsCons he ht => cases ht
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
  | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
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
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {α : Lifetime} {p c f : BC.Ty}
    (hr : EnvRead Ω ρ v) (hα : BC.LftLive Γ α)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some α) p c none f)) : False :=
  BorrowCheck.LLBCA.no_live_reserved_empty_future hwf hcl hval hacyc (Finset.empty_subset _) hr
    .empty hα hs
    (hs.closed hwf.declsWf (Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr))

/-- No value of `Ω` has an empty set of variants as a shared view, in a context `Γ` where
    every value read in `Ω` is valid and that `Env.hctx Γ₀ Ω` derives (a corollary of
    `PlaceEval.normalize_variants_aux_hctx`). -/
theorem Env.WellFormedAndLive.no_empty_variants_view_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω) (hcl : BC.Ctx.Le (Env.hctx Γ₀ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ Γ v (.variants T τs V))
    (hV : ∀ n, BC.Variants.lookup V n = none) : False := by
  rcases PlaceEval.normalize_variants_aux_hctx Ω.loanSet.card hwf hcl hval hacyc
      (Finset.empty_subset _) (by simp) (Or.inl rfl) hr
      (PlaceEval.base (Γ := Γ) (π := ρ) (k := .immut) rfl rfl) hs (hval hr) Env.ZeroReach.empty with
    ⟨c, μs, -, -, -, -, -, -, hlk, -⟩ | ⟨c, μs, -, -, -, -, hlk, -⟩
  · rw [hV c] at hlk
    cases hlk
  · rw [hV c] at hlk
    cases hlk

/-- `no_empty_variants_view_le` in `Env.hctx Γ Ω`. -/
theorem Env.WellFormedAndLive.no_empty_variants_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.variants T τs V))
    (hV : ∀ n, BC.Variants.lookup V n = none) : False :=
  hwf.no_empty_variants_view_le (BC.Ctx.Le.refl _) (fun h => hwf.allLive_read_hctx h) hacyc hr
    hs hV

/-- Access coherence of a shared view of a value of `Ω`, in a context `Γ` where every value read
    in `Ω` is valid and that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormedAndLive.accessCoherent_of_valid_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Ty}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ Γ v source) :
    BC.AccessCoherent D Δ.toBC Γ source := by
  intro σ P Pi leaf hl hview ha hleaf
  have hv := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr
  have hs' := SharedSubtypeVT.trans hwf.declsWf hv hs hview
  obtain ⟨out, π, hp, ht, hout⟩ := placeEval_shared_subtype_of_valid_le hwf hcl hval hacyc ha
    (.immut rfl rfl) v hs' ρ ρ hl hr
  obtain ⟨π', hr'⟩ := hp.envRead_output hr
  rcases hleaf with ⟨α, p, c, f, rfl, hα⟩ | ⟨T, τs, V, rfl, hV⟩
  · exact hwf.no_live_reserved_empty_future_le hcl hval hacyc hr' hα ht
  · exact hwf.no_empty_variants_view_le hcl hval hacyc hr' ht hV

/-- `accessCoherent_of_valid` in `Env.hctx Γ Ω`, where every value of `Ω` is valid. -/
theorem Env.WellFormedAndLive.accessCoherent_hctx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Ty}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v source) :
    BC.AccessCoherent D Δ.toBC (Env.hctx Γ Ω) source :=
  (hwf.hctx_self hX).accessCoherent_of_valid_le
    (by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _) (fun h => hwf.allLive_read_hctx h)
    hacyc hr hs

/-- The shared views of the values of `Ω` in `Env.hctx Γ Ω` have no empty set of variants as a
    shared view. -/
theorem Env.WellFormedAndLive.noEmptyView
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Ty}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v source) :
    BC.NoEmptyView D Δ.toBC (Env.hctx Γ Ω) source := by
  intro T τs V hV hsub
  have hv := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr
  exact hwf.no_empty_variants_view hacyc hr (SharedSubtypeVT.trans hwf.declsWf hv hs hsub) hV

end BorrowCheck.LLBCA

end
