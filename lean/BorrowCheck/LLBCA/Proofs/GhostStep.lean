/-
  BorrowCheck.LLBCA.Proofs.GhostStep — facts about `ghost_step` (Subtype-Ghost)

  A ghost step (`GhostStep`, `doc/Proofs/llbca.typ` § Subtyping) only replaces the ghost
  type of a dead or cyclic mutable borrow, of an activated reserved loan or of an
  if-then-else value, together with its pin: it changes no subvalue.
-/
module

public import BorrowCheck.LLBCA.Proofs.HiddenLists
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A ghost step leaves the hidden lists unchanged. -/
theorem GhostStep.hiddenLists_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (h : GhostStep D Δ Γ v v') : v'.hiddenLists = v.hiddenLists := by
  cases h
  case deadMutBorrow hv hv' _ _ _ =>
    subst hv hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)),
      Value.hiddenLists_leaf (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))]
  case cyclicMutBorrow hv hv' _ _ _ =>
    subst hv hv'
    rw [Value.hiddenLists_cyclicMutBorrow, Value.hiddenLists_cyclicMutBorrow]
  case activatedResLoan hv hv' _ _ _ =>
    subst hv hv'
    rw [Value.hiddenLists_activatedResLoan, Value.hiddenLists_activatedResLoan]
  case ifThenElse hv hv' _ _ _ =>
    subst hv hv'
    rw [Value.hiddenLists_ifThenElse, Value.hiddenLists_ifThenElse]

/-- The values whose ghost type a ghost step replaces. Proof-only. -/
def Value.IsGhostHolder : Value → Prop
  | .deadMutBorrow .. | .cyclicMutBorrow .. | .activatedResLoan .. | .ifThenElse .. => True
  | _ => False

/-- Both ends of a ghost step are ghost holders. -/
theorem GhostStep.isHolder {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (h : GhostStep D Δ Γ v v') : v.IsGhostHolder ∧ v'.IsGhostHolder := by
  cases h
  case deadMutBorrow hv hv' _ _ _ =>
    subst hv hv'
    exact ⟨trivial, trivial⟩
  case cyclicMutBorrow hv hv' _ _ _ =>
    subst hv hv'
    exact ⟨trivial, trivial⟩
  case activatedResLoan hv hv' _ _ _ =>
    subst hv hv'
    exact ⟨trivial, trivial⟩
  case ifThenElse hv hv' _ _ _ =>
    subst hv hv'
    exact ⟨trivial, trivial⟩

/-- A ghost step leaves every child unchanged. -/
theorem GhostStep.childAt_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (h : GhostStep D Δ Γ v v') (e : PathElem) : v'.childAt e = v.childAt e := by
  cases h
  case deadMutBorrow hv hv' _ _ _ =>
    subst hv hv'
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case cyclicMutBorrow hv hv' _ _ _ =>
    subst hv hv'
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case activatedResLoan hv hv' _ _ _ =>
    subst hv hv'
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case ifThenElse hv hv' _ _ _ =>
    subst hv hv'
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- A read in the source of a ghost step is a read in its target, except at the root. -/
theorem GhostStep.read_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' w : Value}
    {Q : PathElems} (h : GhostStep D Δ Γ v v') (hr : Read v Q w) :
    Read v' Q w ∨ (Q = [] ∧ w = v) := by
  cases Q with
  | nil => exact Or.inr ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e Q =>
      left
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
      exact Read.cons_iff.mpr ⟨c, (h.childAt_eq e).trans hc, hr⟩

/-- A read in the target of a ghost step is a read in its source, except at the root. -/
theorem GhostStep.read_bwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' w : Value}
    {Q : PathElems} (h : GhostStep D Δ Γ v v') (hr : Read v' Q w) :
    Read v Q w ∨ (Q = [] ∧ w = v') := by
  cases Q with
  | nil => exact Or.inr ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e Q =>
      left
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
      exact Read.cons_iff.mpr ⟨c, (h.childAt_eq e).symm.trans hc, hr⟩

/-- A ghost step from a cyclic mutable borrow keeps its loan, set, lifetime, promise and
    content. -/
theorem GhostStep.cyclicMutBorrow_src {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (h : GhostStep D Δ Γ (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) v') :
    ∃ τ', v' = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ' τ' v_c := by
  cases h
  case deadMutBorrow hv _ _ _ _ => cases hv
  case cyclicMutBorrow hv hv' _ _ _ =>
    cases hv
    exact ⟨_, hv'⟩
  case activatedResLoan hv _ _ _ _ => cases hv
  case ifThenElse hv _ _ _ _ => cases hv

/-- A ghost step to a cyclic mutable borrow comes from one with the same loan, set,
    lifetime, promise and content. -/
theorem GhostStep.cyclicMutBorrow_tgt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (h : GhostStep D Δ Γ v (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ σ_0 σ, v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p σ_0 σ v_c := by
  cases h
  case deadMutBorrow _ hv' _ _ _ => cases hv'
  case cyclicMutBorrow hv hv' _ _ _ =>
    cases hv'
    exact ⟨_, _, hv⟩
  case activatedResLoan _ hv' _ _ _ => cases hv'
  case ifThenElse _ hv' _ _ _ => cases hv'

/-- A ghost step from an if-then-else value keeps its symbol, branch and value. -/
theorem GhostStep.ifThenElse_src {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v' : Value} {s : SymbolId} {b : Bool} {w : Value} {τ_i_0 τ : BC.Value}
    (h : GhostStep D Δ Γ (.ifThenElse s b w τ_i_0 τ) v') :
    ∃ τ', v' = .ifThenElse s b w τ' τ' := by
  cases h
  case deadMutBorrow hv _ _ _ _ => cases hv
  case cyclicMutBorrow hv _ _ _ _ => cases hv
  case activatedResLoan hv _ _ _ _ => cases hv
  case ifThenElse hv hv' _ _ _ =>
    cases hv
    exact ⟨_, hv'⟩

/-- A ghost step from an activated reserved loan keeps everything but its current. -/
theorem GhostStep.activatedResLoan_src {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v' : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {v_l : Value}
    (h : GhostStep D Δ Γ (.activatedResLoan α τ_p τ_c β τ_f v_l) v') :
    ∃ τ', v' = .activatedResLoan α τ_p τ' β τ_f v_l := by
  cases h
  case deadMutBorrow hv _ _ _ _ => cases hv
  case cyclicMutBorrow hv _ _ _ _ => cases hv
  case activatedResLoan hv hv' _ _ _ =>
    cases hv
    exact ⟨_, hv'⟩
  case ifThenElse hv _ _ _ _ => cases hv

/-! ### The kill-step contexts of design G -/

/-- No constraint of `Γ` has an endpoint in the hidden lists of `v` (`hidden_wf` 1 for the
    values of an environment). Proof-only. -/
def Value.ListsFree (Γ : BC.LftCtx) (v : Value) : Prop :=
  ∀ c ∈ Γ.constraints, c.shorter ∉ v.hiddenLists ∧ c.longer ∉ v.hiddenLists

theorem Value.ListsFree.read {Γ : BC.LftCtx} {v w : Value} {P : PathElems}
    (h : v.ListsFree Γ) (hr : Read v P w) : w.ListsFree Γ :=
  fun c hc => ⟨fun hs => (h c hc).1 (hr.hiddenLists_subset hs),
    fun hl => (h c hc).2 (hr.hiddenLists_subset hl)⟩

theorem Value.ListsFree.of_subset {Γ : BC.LftCtx} {v w : Value} (h : v.ListsFree Γ)
    (hs : w.hiddenLists ⊆ v.hiddenLists) : w.ListsFree Γ :=
  fun c hc => ⟨fun h' => (h c hc).1 (hs h'), fun h' => (h c hc).2 (hs h')⟩

/-- List freedom only depends on the constraints of the context. -/
theorem Value.ListsFree.of_constraints_subset {Γ Γ' : BC.LftCtx} {v : Value}
    (h : v.ListsFree Γ) (hc : Γ'.constraints ⊆ Γ.constraints) : v.ListsFree Γ' :=
  fun c hc' => h c (hc hc')

/-- A value whose hidden lists hold hidden lifetimes is list-free in a context whose
    constraints avoid the hidden lifetimes (`hidden_wf` 1). -/
theorem Value.ListsFree.of_subset_hidden {Γ : LftCtx} {v : Value}
    (hc : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden)
    (hs : v.hiddenLists ⊆ Γ.hidden) : v.ListsFree Γ.toLftCtx :=
  fun c hcm => ⟨fun h => (hc c.shorter c.longer hcm).1 (hs h),
    fun h => (hc c.shorter c.longer hcm).2 (hs h)⟩

/-- List freedom of a value whose hidden lists come from two list-free values. -/
theorem Value.ListsFree.of_subset_union {Γ : BC.LftCtx} {u v w : Value} (hu : u.ListsFree Γ)
    (hv : v.ListsFree Γ) (hs : w.hiddenLists ⊆ u.hiddenLists ∪ v.hiddenLists) :
    w.ListsFree Γ := by
  intro c hcm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Finset.mem_union.mp (hs h) with h' | h'
    · exact (hu c hcm).1 h'
    · exact (hv c hcm).1 h'
  · rcases Finset.mem_union.mp (hs h) with h' | h'
    · exact (hu c hcm).2 h'
    · exact (hv c hcm).2 h'

/-- List freedom of a value whose hidden lists come from a list-free value or from the hidden
    lifetimes, in a context whose constraints avoid the hidden lifetimes. -/
theorem Value.ListsFree.of_subset_union_hidden {Γ : LftCtx} {v w : Value}
    (hv : v.ListsFree Γ.toLftCtx)
    (hc : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden)
    (hs : w.hiddenLists ⊆ v.hiddenLists ∪ Γ.hidden) : w.ListsFree Γ.toLftCtx := by
  intro c hcm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Finset.mem_union.mp (hs h) with h' | h'
    · exact (hv c hcm).1 h'
    · exact (hc c.shorter c.longer hcm).1 h'
  · rcases Finset.mem_union.mp (hs h) with h' | h'
    · exact (hv c hcm).2 h'
    · exact (hc c.shorter c.longer hcm).2 h'

theorem Value.ListsFree.of_hiddenLists_empty {Γ : BC.LftCtx} {v : Value}
    (h : v.hiddenLists = ∅) : v.ListsFree Γ :=
  fun _ _ => ⟨fun hm => by simp [h] at hm, fun hm => by simp [h] at hm⟩

/-- `Γ ∖ L` drops nothing when no constraint has an endpoint in `L`. -/
theorem LftCtx.toLftCtx_dropConstraints_of_free {Γ : LftCtx} {L : Finset Lifetime}
    (h : ∀ c ∈ Γ.constraints, c.shorter ∉ L ∧ c.longer ∉ L) :
    (Γ.dropConstraints L).toLftCtx = Γ.toLftCtx := by
  have hc : Γ.constraints.filter (fun c => c.shorter ∉ L ∧ c.longer ∉ L) = Γ.constraints :=
    Finset.filter_true_of_mem h
  cases Γ with
  | mk toLftCtx hidden sealed =>
      cases toLftCtx
      simp only [LftCtx.dropConstraints] at hc ⊢
      simp only [hc]

/-- `Γ ∪ {∅}` is `Γ`. -/
@[simp] theorem LftCtx.toLftCtx_addLiveSet_empty (Γ : LftCtx) :
    (Γ.addLiveSet ∅).toLftCtx = Γ.toLftCtx := by
  cases Γ with
  | mk toLftCtx hidden sealed =>
      cases toLftCtx
      simp [LftCtx.addLiveSet]

/-- The A1 kill-step context with `V = ∅` is `kill(Γ, β^?)` when the hidden lists of the
    content are free in `Γ`. -/
theorem LftCtx.toLftCtx_killStepCtx_empty {Γ : LftCtx} {v : Value} (β : Option Lifetime)
    (h : v.ListsFree Γ.toLftCtx) :
    (((Γ.dropConstraints v.hiddenLists).addLiveSet ∅).kill β).toLftCtx =
      (Γ.kill β).toLftCtx := by
  rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill, LftCtx.toLftCtx_addLiveSet_empty,
    LftCtx.toLftCtx_dropConstraints_of_free h]

/-- The kill-step premises of Forgettable-MutableBorrow / -ReservedLoan (design G, with
    the A1 context), for the borrow (or loan) lifetime `β^?`, the content `v_c`, the
    promise `τ_p`, the hide set `H` and the fresh set `V`. Proof-only. -/
def KillStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (β : Option Lifetime) (v_c : Value)
    (τ_p : BC.Value) (H V : Finset Lifetime) : Prop :=
  V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪ optionalLifetimeSet β) = ∅ ∧
    H ⊆ v_c.hiddenLists ∪ V ∧ Value.LocalVis H v_c ∧
    ∃ κ_c τ_c, GhostView D v_c κ_c ∧
      BC.Subtype D Δ.toBC (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) ∅
        κ_c τ_c ∧
      ExtSubtype .permissive D Δ.toBC
        (BC.ExtLftCtx.mk (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) H ∅ ∅)
        ∅ .regular τ_c τ_p

theorem KillStep.intro {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {β : Option Lifetime}
    {v_c : Value} {τ_p κ_c τ_c : BC.Value} {H V : Finset Lifetime}
    (hV : V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
      optionalLifetimeSet β) = ∅)
    (hHl : H ⊆ v_c.hiddenLists ∪ V) (hloc : Value.LocalVis H v_c) (hgv : GhostView D v_c κ_c)
    (hpre : BC.Subtype D Δ.toBC (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) ∅
      κ_c τ_c)
    (hsub : ExtSubtype .permissive D Δ.toBC
      (BC.ExtLftCtx.mk (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) H ∅ ∅)
      ∅ .regular τ_c τ_p) :
    KillStep D Δ Γ β v_c τ_p H V :=
  ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩

/-- The killed lifetime of a kill-step whose side condition holds is not in the hide set:
    a member of `H` equal to `β^?` lies outside `V`, so `H ∖ V ≠ ∅`. -/
theorem KillStep.ne_of_mem_H {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {β : Option Lifetime}
    {v_c : Value} {τ_p : BC.Value} {H V : Finset Lifetime}
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) (hk : KillStep D Δ Γ β v_c τ_p H V) :
    ∀ x ∈ H, β ≠ some x := by
  rintro x hx rfl
  obtain ⟨hV, hHl, -⟩ := hk
  have hxV : x ∉ V := fun h => by
    have hm : x ∈ V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet (some x)) :=
      Finset.mem_inter.mpr ⟨h, Finset.mem_union_right _ (by simp [optionalLifetimeSet])⟩
    rw [hV] at hm
    exact Finset.notMem_empty x hm
  have hne : H \ V ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxV⟩⟩
  rcases Finset.mem_union.mp (hHl hx) with hl | hv
  · exact hnl hne x rfl hl
  · exact hxV hv

/-- With `H ∖ V = ∅`, the side condition of the kill-step holds vacuously. -/
theorem KillStep.notInHiddenLists_of_sdiff_empty {β : Option Lifetime} {v_c : Value}
    {H V : Finset Lifetime} (h : H \ V = ∅) : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c :=
  fun hne => absurd h hne

/-- The side condition of a kill-step moved to a content with the same hidden lists and to a
    kill-step with the same `H ∖ V`. -/
theorem Value.NotInHiddenLists.transport {β : Option Lifetime} {v w : Value}
    {H V H' V' : Finset Lifetime} (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v)
    (hHV : H' \ V' = H \ V) (hl : w.hiddenLists = v.hiddenLists) :
    H' \ V' ≠ ∅ → Value.NotInHiddenLists β w := by
  intro hne
  rw [Value.NotInHiddenLists, hl]
  exact hnl (hHV ▸ hne)

/-- Forgettable-MutableBorrow from its kill-step. -/
theorem Forgettable.mutBorrow_of_killStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value} {H V : Finset Lifetime}
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) (hk : KillStep D Δ Γ β v_c τ_p H V)
    (hf : Forgettable D Δ (Γ.extendC (LftOptConstraint.leSet β (H \ V)))
      (BC.LftSet.filterLe Γ β Α) true v_c) :
    Forgettable D Δ Γ Α inside (.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c) := by
  obtain ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩ := hk
  exact .mutBorrow rfl hnl hV hHl hloc hgv hpre hsub hf

/-- Forgettable-ReservedLoan from its kill-step. -/
theorem Forgettable.resLoan_of_killStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    {H V : Finset Lifetime}
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists α v_c) (hk : KillStep D Δ Γ α v_c τ_p H V)
    (hf : Forgettable D Δ (Γ.extendC (LftOptConstraint.leSet α (H \ V)))
      (BC.LftSet.filterLe Γ α Α) true v_c)
    (hbc : BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan β (latestFuture τ_f τs))) :
    Forgettable D Δ Γ Α inside (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
  obtain ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩ := hk
  exact .resLoan rfl hnl hV hHl hloc hgv hpre hsub hf hbc

/-- The kill-step of a lifetime `α^?` already dead in `Γ` is the kill-step of `∅`. -/
theorem KillStep.of_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
    {v_c : Value} {τ_p : BC.Value} {H V : Finset Lifetime}
    (hd : BC.LftDead Γ.toLftCtx α) (hk : KillStep D Δ Γ α v_c τ_p H V) :
    KillStep D Δ Γ none v_c τ_p H V := by
  obtain ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩ := hk
  have hd' : BC.LftDead ((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).toLftCtx α := by
    cases hd with
    | empty => exact .empty
    | @mem a ha =>
        refine .mem fun hl => ?_
        rcases Finset.mem_union.mp hl with hl | hl
        · exact ha hl
        · have hm : a ∈ V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
              optionalLifetimeSet (some a)) :=
            Finset.mem_inter.mpr ⟨hl, Finset.mem_union_right _ (by simp [optionalLifetimeSet])⟩
          rw [hV] at hm
          exact absurd hm (Finset.notMem_empty a)
  have hctx : (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill α).toLftCtx =
      (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill none).toLftCtx := by
    rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill, BC.LftCtx.kill_eq_of_dead hd']
    rfl
  refine ⟨?_, hHl, hloc, κ_c, τ_c, hgv, ?_, ?_⟩
  · refine Finset.subset_empty.mp fun x hx => ?_
    rw [← hV]
    obtain ⟨hxV, hx⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨hxV, ?_⟩
    simp only [optionalLifetimeSet, Finset.union_empty] at hx
    exact Finset.mem_union_left _ hx
  · rw [← hctx]
    exact hpre
  · rw [← hctx]
    exact hsub

/-- `local_vis(∅, v)`. -/
theorem Value.LocalVis.empty (v : Value) : Value.LocalVis ∅ v := by
  intro η hη
  simp at hη

/-- Outside sealed positions, the type branch of an if-then-else value may become any
    compatible, valid and well-formed type (Subtype-IfThenElse then Subtype-Ghost); in
    particular a type obtained by BC's ExtSubtype-IfThenElse, folds and unfolds included. -/
theorem Subtype.ifThenElse_ghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {s : SymbolId} {b : Bool} {v v' : Value}
    {τ_i_0 τ τ' : BC.Value} (hsealed : Γ.sealed = false) (hv : Subtype D Δ Γ Α Λ v v')
    (hc : BC.Compat D τ τ') (hval : τ'.AllValidLifetimes Γ)
    (hwf : τ'.WellFormed D Δ.toBC) :
    Subtype D Δ Γ Α Λ (.ifThenElse s b v τ_i_0 τ) (.ifThenElse s b v' τ' τ') :=
  .transRule (.ifThenElse rfl rfl hv (.refl rfl))
    (.ghost hsealed (.ifThenElse rfl rfl hc hval hwf))

end BorrowCheck.LLBCA

end
