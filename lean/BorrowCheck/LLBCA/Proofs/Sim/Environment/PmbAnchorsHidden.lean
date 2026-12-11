module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

/-!
# Hidden fold anchors below the pinned mutable borrows

Proof-only (`reports/bc3-hcs-design-v17.md` R27.7 §2.4 item 4 and R27.9 §4; `reports/bc3-inv-p9.md`
§2.2 `hpmb`; `reports/bc3-refute-r272.md` F6, `reports/bc3-refute-r273.md` L8).

`Env.PmbAnchorsHidden Γ Ω`: the content of every pinned mutable borrow whose initial lifetime is live in
`Γ^Ω` has dead fold anchors in `Γ^Ω` (`Value.AnchorsDead`), i.e. every anchored fold of that content with
a live anchor lies below a `⊥` of the content. This is the form `hpmb` of `reports/bc3-inv-p9.md` §2.2
and the positional form of the design (`Value.PmbAnchorsHidden.not_live_anchor`: a fold read along a
bottom-free path of the content has a dead anchor).

The predicate is a conjunct of the simulation invariant (defined in `Invariant.lean`). This
file gives its value-level form, its transport along reads, context shrinking and writes; the
per-step preservation lemmas are in `Reorg/PmbAnchorsHiddenSteps.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: the content of every pinned mutable borrow of `v` whose initial lifetime satisfies
    the guard `G` has dead fold anchors in `K`. `Value.PmbAnchorsHidden` is the guard "live in `K`";
    `Value.PmbDeadAll` (`Call/Frame/ContainerCover.lean`) is the trivial guard. The transport lemmas
    below never inspect the guard, so they hold for every `G`. -/
def Value.PmbAnchorsHiddenG (G : Lifetime → Prop) (K : BC.LftCtx) (v : Value) : Prop :=
  ∀ (Q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime) (τ_p_0 τ_p τ_c : BC.Ty)
    (u : Value), Read v Q (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) → G α₀ → u.AnchorsDead K

/-- The value-level form of `Env.PmbAnchorsHidden`, in a context `K` (`Γ^Ω` for a binding of
    `Ω`). -/
def Value.PmbAnchorsHidden (K : BC.LftCtx) (v : Value) : Prop :=
  Value.PmbAnchorsHiddenG (fun α₀ => ¬ BC.LftDead K (some α₀)) K v

/-! ### Basic transport -/

/-- `Env.PmbAnchorsHidden` is the value-level form at every binding. -/
theorem Env.pmbAnchorsHidden_iff {Γ : BC.LftCtx} {Ω : Env} :
    Env.PmbAnchorsHidden Γ Ω ↔
      ∀ b v, (b, v) ∈ Ω.bindings → Value.PmbAnchorsHidden (Env.hctx Γ Ω) v := by
  constructor
  · intro h b v hm Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact h ⟨i, Q⟩ ℓ α₀ β τ_p_0 τ_p τ_c u
      (.base (by simp [Env.lookup, hi]) hr) hα
  · intro h π ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
    cases hr with
    | base hl hr =>
        obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hl
        exact h b _ hm _ ℓ α₀ β τ_p_0 τ_p τ_c u hr hα

/-- The value-level form descends along reads. -/
theorem Value.PmbAnchorsHiddenG.read {G : Lifetime → Prop} {K : BC.LftCtx} {v c : Value}
    {P : PathElems}
    (h : Value.PmbAnchorsHiddenG G K v) (hr : Read v P c) : Value.PmbAnchorsHiddenG G K c :=
  fun Q ℓ α₀ β τ_p_0 τ_p τ_c u hc hα => h (P ++ Q) ℓ α₀ β τ_p_0 τ_p τ_c u (hr.append hc) hα

/-- `Value.PmbAnchorsHiddenG.read` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.read {K : BC.LftCtx} {v c : Value} {P : PathElems}
    (h : Value.PmbAnchorsHidden K v) (hr : Read v P c) : Value.PmbAnchorsHidden K c :=
  Value.PmbAnchorsHiddenG.read h hr

/-- The value-level form survives a shrinking of the live lifetimes: a pinned borrow live in the
    smaller context is live in the larger, and an anchor dead in the larger is dead in the smaller. -/
theorem Value.PmbAnchorsHidden.mono {K K' : BC.LftCtx} {v : Value} (hl : K'.live ⊆ K.live)
    (h : Value.PmbAnchorsHidden K v) : Value.PmbAnchorsHidden K' v := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
  have hα' : ¬ BC.LftDead K (some α₀) := fun hd =>
    hα (.dead rfl fun hm => (BC.LftDead.some_iff.mp hd) (hl hm))
  refine (h Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα').mono ?_
  intro ζ hζ
  cases hζ with
  | dead hα_eq hn => exact .dead hα_eq fun hm => hn (hl hm)
  | emptyDead h => exact .emptyDead h

/-- `Env.PmbAnchorsHidden` survives a change of the context and of the environment that keeps the
    bindings' value-level forms and shrinks the live lifetimes of `Γ^Ω`. -/
theorem Env.PmbAnchorsHidden.of_bindings {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hl : (Env.hctx Γ' Ω').live ⊆ (Env.hctx Γ Ω).live)
    (h : ∀ b v, (b, v) ∈ Ω'.bindings → Value.PmbAnchorsHidden (Env.hctx Γ Ω) v) :
    Env.PmbAnchorsHidden Γ' Ω' :=
  Env.pmbAnchorsHidden_iff.mpr fun b v hm => (h b v hm).mono hl

/-- `Env.PmbAnchorsHidden` with the same bindings and fewer live lifetimes in `Γ^Ω` (e.g. a killed
    context: `reports/bc3-inv-p9.md` §3, "monotone from `hctx(Γ, Ω)` to `hctx(kill(Γ, Α), Ω)`"). -/
theorem Env.PmbAnchorsHidden.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hl : (Env.hctx Γ' Ω).live ⊆ (Env.hctx Γ Ω).live) (h : Env.PmbAnchorsHidden Γ Ω) :
    Env.PmbAnchorsHidden Γ' Ω :=
  Env.PmbAnchorsHidden.of_bindings hl (Env.pmbAnchorsHidden_iff.mp h)

/-- The positional form of the design (R27.7 §2.4 item 4): below a pinned mutable borrow whose
    initial lifetime is live, a fold read along a bottom-free path of the content has a dead
    anchor. -/
theorem Value.PmbAnchorsHidden.not_live_anchor {K : BC.LftCtx} {v : Value}
    (h : Value.PmbAnchorsHidden K v) {Q₀ Q₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value}
    (hpmb : Read v Q₀ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) (hα : ¬ BC.LftDead K (some α₀))
    (hbot : PathElem.bot ∉ Q₁) {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {z : Lifetime} {φ : Bool}
    (hy : Read u Q₁ (.adt T n cons αs τs υs ηs (some z) φ)) : z ∉ K.live := by
  have hd := hy.anchorsDead hbot (h Q₀ ℓ α₀ β τ_p_0 τ_p τ_c u hpmb hα)
  exact BC.LftDead.some_iff.mp hd.1

/-! ### Writes -/

/-- Inversion of a write whose result is a pinned mutable borrow, below the root: the written
    value was a pinned mutable borrow with the same header, and the write went into its
    content. -/
theorem Write.pinnedMutBorrow_inv {old nt : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value}
    (hw : Write old S nt (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) (hS : S ≠ []) :
    ∃ (u₀ : Value) (S' : PathElems), S = .deref :: S' ∧
      old = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u₀ ∧ Write u₀ S' nt u := by
  cases hw with
  | base hp _ => exact absurd hp hS
  | pinnedMutBorrow hv hp hout hw' =>
      subst hv hp
      injection hout with h₁ h₂ h₃ h₄ h₅ h₆ h₇
      subst h₁ h₂ h₃ h₄ h₅ h₆ h₇
      exact ⟨_, _, rfl, rfl, hw'⟩
  | _ => simp_all

/-- **Writes keep the value-level form**: the written value has it, and either the overwritten
    value lies below no pinned mutable borrow, or the write keeps dead fold anchors
    (`hnd`, e.g. a value whose fold anchors are those of the overwritten one, or are dead). -/
theorem Value.PmbAnchorsHiddenG.write {G : Lifetime → Prop} {K : BC.LftCtx} {w w' nt old : Value}
    {P : PathElems}
    (hw : Write w P nt w') (hr : Read w P old) (h : Value.PmbAnchorsHiddenG G K w)
    (hnt : Value.PmbAnchorsHiddenG G K nt)
    (hnd : (∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
        (τ_p_0 τ_p τ_c : BC.Ty) (u : Value),
        P = R ++ .deref :: S ∧ Read w R (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) →
      old.AnchorsDead K → nt.AnchorsDead K) :
    Value.PmbAnchorsHiddenG G K w' := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hread hα
  rcases hw.read_cases hread with ⟨-, hr'⟩ | ⟨S, rfl, hn⟩ | ⟨S, rfl, hS, old', hro, hwo⟩
  · exact h Q ℓ α₀ β τ_p_0 τ_p τ_c u hr' hα
  · exact hnt S ℓ α₀ β τ_p_0 τ_p τ_c u hn hα
  · obtain ⟨u₀, S', rfl, rfl, hwu⟩ := hwo.pinnedMutBorrow_inv hS
    obtain ⟨m, hm, hmo⟩ := hr.split
    obtain rfl := Read.det hm hro
    obtain ⟨c, hc, hco⟩ := Read.cons_iff.mp hmo
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact hwu.anchorsDead_of_read hco
      (hnd ⟨Q, S', ℓ, α₀, β, τ_p_0, τ_p, τ_c, u₀, rfl, hro⟩)
      (h Q ℓ α₀ β τ_p_0 τ_p τ_c u₀ hro hα)

/-- `Value.PmbAnchorsHiddenG.write` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.write {K : BC.LftCtx} {w w' nt old : Value} {P : PathElems}
    (hw : Write w P nt w') (hr : Read w P old) (h : Value.PmbAnchorsHidden K w)
    (hnt : Value.PmbAnchorsHidden K nt)
    (hnd : (∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
        (τ_p_0 τ_p τ_c : BC.Ty) (u : Value),
        P = R ++ .deref :: S ∧ Read w R (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) →
      old.AnchorsDead K → nt.AnchorsDead K) :
    Value.PmbAnchorsHidden K w' :=
  Value.PmbAnchorsHiddenG.write hw hr h hnt hnd

/-- `Value.PmbAnchorsHiddenG` at every binding of `Ω`, in the fixed context `K`. -/
def Env.PmbAnchorsHiddenGIn (G : Lifetime → Prop) (K : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ b v, (b, v) ∈ Ω.bindings → Value.PmbAnchorsHiddenG G K v

/-- `Env.PmbAnchorsHidden` with the context `K` fixed: the value-level form in `K` at every
    binding. `Env.PmbAnchorsHidden Γ Ω` is `Env.PmbAnchorsHiddenIn (Γ^Ω) Ω`
    (`Env.pmbAnchorsHidden_iff_in`); the fixed form survives the intermediate states of a
    two-write step, whose `Γ^Ω` may differ. -/
def Env.PmbAnchorsHiddenIn (K : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ b v, (b, v) ∈ Ω.bindings → Value.PmbAnchorsHidden K v

theorem Env.pmbAnchorsHidden_iff_in {Γ : BC.LftCtx} {Ω : Env} :
    Env.PmbAnchorsHidden Γ Ω ↔ Env.PmbAnchorsHiddenIn (Env.hctx Γ Ω) Ω :=
  Env.pmbAnchorsHidden_iff

/-- The value-level form of the value at a path. -/
theorem Env.PmbAnchorsHiddenGIn.envRead {G : Lifetime → Prop} {K : BC.LftCtx} {Ω : Env} {π : Path}
    {v : Value}
    (h : Env.PmbAnchorsHiddenGIn G K Ω) (hr : EnvRead Ω π v) : Value.PmbAnchorsHiddenG G K v := by
  cases hr with
  | base hl hr₀ =>
      obtain ⟨b₀, hm⟩ := Env.mem_bindings_of_lookup hl
      exact (h b₀ _ hm).read hr₀

/-- `Env.PmbAnchorsHiddenGIn.envRead` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHiddenIn.envRead {K : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (h : Env.PmbAnchorsHiddenIn K Ω) (hr : EnvRead Ω π v) : Value.PmbAnchorsHidden K v :=
  Env.PmbAnchorsHiddenGIn.envRead h hr

/-- **Environment writes keep the fixed-context form**, when the written value has the
    value-level form, and the write keeps dead fold anchors whenever it lies below a pinned mutable
    borrow (`hnd`, guarded by the position of the write). -/
theorem Env.PmbAnchorsHiddenGIn.envWrite {G : Lifetime → Prop} {K : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {nt old : Value}
    (h : Env.PmbAnchorsHiddenGIn G K Ω) (hw : EnvWrite Ω π nt Ω') (hr : EnvRead Ω π old)
    (hnt : Value.PmbAnchorsHiddenG G K nt)
    (hnd : (∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
        (τ_p_0 τ_p τ_c : BC.Ty) (u : Value), π.projs = R ++ .deref :: S ∧
        EnvRead Ω ⟨π.pos, R⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) →
      old.AnchorsDead K → nt.AnchorsDead K) :
    Env.PmbAnchorsHiddenGIn G K Ω' := by
  cases hw with
  | @base root out hl₀ hwv hΩ =>
      subst hΩ
      obtain ⟨⟨b₀, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl₀
      simp only at hv
      subst hv
      have hro : Read r π.projs old := by
        cases hr with
        | base hl' hinner =>
            rw [hl₀] at hl'
            cases hl'
            exact hinner
      intro b v hp
      rw [Env.bindings_update _ _ _ hget] at hp
      rcases List.mem_or_eq_of_mem_set hp with hp | heq
      · exact h b v hp
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        refine Value.PmbAnchorsHiddenG.write hwv hro (h _ _ (List.mem_of_getElem? hget)) hnt ?_
        rintro ⟨R, S, ℓ, α₀, β, τ_p_0, τ_p, τ_c, u, hP, hR⟩
        exact hnd ⟨R, S, ℓ, α₀, β, τ_p_0, τ_p, τ_c, u, hP, .base hl₀ hR⟩

/-- `Env.PmbAnchorsHiddenGIn.envWrite` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHiddenIn.envWrite {K : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt old : Value}
    (h : Env.PmbAnchorsHiddenIn K Ω) (hw : EnvWrite Ω π nt Ω') (hr : EnvRead Ω π old)
    (hnt : Value.PmbAnchorsHidden K nt)
    (hnd : (∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
        (τ_p_0 τ_p τ_c : BC.Ty) (u : Value), π.projs = R ++ .deref :: S ∧
        EnvRead Ω ⟨π.pos, R⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) →
      old.AnchorsDead K → nt.AnchorsDead K) :
    Env.PmbAnchorsHiddenIn K Ω' :=
  Env.PmbAnchorsHiddenGIn.envWrite h hw hr hnt hnd

/-- The fixed-context form in a context with fewer live lifetimes. -/
theorem Env.PmbAnchorsHiddenIn.mono {K K' : BC.LftCtx} {Ω : Env} (hl : K'.live ⊆ K.live)
    (h : Env.PmbAnchorsHiddenIn K Ω) : Env.PmbAnchorsHiddenIn K' Ω :=
  fun b v hm => (h b v hm).mono hl

/-- **Environment writes keep `Env.PmbAnchorsHidden`**, when the written value has the value-level
    form, the write keeps dead fold anchors whenever it lies below a pinned mutable borrow (`hnd`),
    and the live lifetimes of `Γ^Ω` do not grow. -/
theorem Env.PmbAnchorsHidden.envWrite {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt old : Value}
    (h : Env.PmbAnchorsHidden Γ Ω) (hw : EnvWrite Ω π nt Ω') (hr : EnvRead Ω π old)
    (hl : (Env.hctx Γ' Ω').live ⊆ (Env.hctx Γ Ω).live)
    (hnt : Value.PmbAnchorsHidden (Env.hctx Γ Ω) nt)
    (hnd : (∃ (R S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
        (τ_p_0 τ_p τ_c : BC.Ty) (u : Value), π.projs = R ++ .deref :: S ∧
        EnvRead Ω ⟨π.pos, R⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) →
      old.AnchorsDead (Env.hctx Γ Ω) → nt.AnchorsDead (Env.hctx Γ Ω)) :
    Env.PmbAnchorsHidden Γ' Ω' :=
  Env.pmbAnchorsHidden_iff_in.mpr
    ((Env.PmbAnchorsHiddenIn.envWrite (Env.pmbAnchorsHidden_iff_in.mp h) hw hr hnt hnd).mono hl)

/-! ### Writes without an old value -/

/-- A write overwrites a value. -/
theorem Write.pmb_read_source {v new out : Value} {P : PathElems} (hwrite : Write v P new out) :
    ∃ old, Read v P old := by
  induction hwrite with
  | ifThenElse hv hp _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .ifThenElse hv hp hr⟩
  | resLoan hv hp _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .resLoan hv hp hr⟩
  | activatedResLoan hv hp _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .activatedResLoan hv hp hr⟩
  | activatedResBorrow hv hp _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .activatedResBorrow hv hp hr⟩
  | cyclicResLoan hv hp _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .cyclicResLoan hv hp hr⟩
  | base hP _ => exact ⟨_, .base hP rfl⟩
  | var hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .var hv hP hr⟩
  | derefBox hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .derefBox hv hP hr⟩
  | derefMutBorrow hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .derefMutBorrow hv hP hr⟩
  | pinnedMutBorrow hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .pinnedMutBorrow hv hP hr⟩
  | cyclicMutBorrow hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .cyclicMutBorrow hv hP hr⟩
  | virtualMutLoan hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .virtualMutLoan hv hP hr⟩
  | deadMutBorrow hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .deadMutBorrow hv hP hr⟩
  | deadShrBorrow hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .deadShrBorrow hv hP hr⟩
  | fakeMutLoan hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .fakeMutLoan hv hP hr⟩
  | bot hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .bot hv hP hr⟩
  | shrLoan hv hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .shrLoan hv hP hr⟩
  | fieldTuple hv hl hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .fieldTuple hv hl hP hr⟩
  | fieldAdt hv hl hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .fieldAdt hv hl hP hr⟩
  | fieldVariants hv hl hP _ _ ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .fieldVariants hv hl hP hr⟩

/-- An environment write overwrites a value. -/
theorem EnvWrite.pmb_envRead_source {Ω Ω' : Env} {π : Path} {nt : Value}
    (hw : EnvWrite Ω π nt Ω') : ∃ old, EnvRead Ω π old := by
  cases hw with
  | base hl hwv _ =>
      obtain ⟨old, hr⟩ := hwv.pmb_read_source
      exact ⟨old, .base hl hr⟩

/-! ### Context-free form under valid lifetimes -/

/-- The contents of the pinned mutable borrows of `v` have their anchored folds below a bottom
    (`Value.AnchorsHidden`). Under valid lifetimes, this is `Value.PmbAnchorsHidden` in every
    context (`Value.PmbAnchorsHidden.contentsHidden`, `Value.PmbContentsHidden.pmbAnchorsHidden`). -/
def Value.PmbContentsHidden (v : Value) : Prop :=
  ∀ (Q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime) (τ_p_0 τ_p τ_c : BC.Ty)
    (u : Value), Read v Q (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) → u.AnchorsHidden

/-- A valid optional lifetime that is dead is empty. -/
theorem BC.LftDead.eq_none_of_liveOpt {K : BC.LftCtx} {ζ : Option Lifetime}
    (hl : BC.LftValid K ζ) (hd : BC.LftDead K ζ) : ζ = none := by
  cases ζ with
  | none => rfl
  | some z => exact absurd (BC.LftValid_some.mp hl) (BC.LftDead.some_iff.mp hd)

mutual
/-- Dead fold anchors of a value with valid lifetimes are empty. -/
theorem Value.AnchorsHidden.of_anchorsDead_valid {K : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes K → v.AnchorsDead K → v.AnchorsHidden
  | .lit _ _, _, _ => trivial
  | .var _ v, hv, h => Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv h
  | .tuple vs, hv, h => Values.AnchorsHidden.of_anchorsDead_valid (vs := vs) hv h
  | .variants _ _ _ vs _, hv, h => Values.AnchorsHidden.of_anchorsDead_valid (vs := vs) hv.1 h
  | .mutLoan .., _, _ => trivial
  | .mutBorrow _ _ _ _ _ v, hv, h => Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.2.2 h
  | .pinnedMutBorrow _ _ _ _ _ _ v, hv, h =>
      Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.2.2.2 h
  | .deadMutBorrow .., _, _ => trivial
  | .cyclicMutLoan .., _, _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, hv, h =>
      Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.2.2.2.2 h
  | .virtualMutLoan _ _ v _ _, hv, h => Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.1 h
  | .fakeMutLoan _ v, hv, h => Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2 h
  | .shrLoan _ _ _ v, hv, h => Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2 h
  | .shrBorrow .., _, _ => trivial
  | .deadShrBorrow .., _, _ => trivial
  | .resBorrow .., _, _ => trivial
  | .activatedResBorrow _ _ _ _ v, hv, h =>
      Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.1 h
  | .cyclicResBorrow .., _, _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, hv, h =>
      Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.2.2.1 h
  | .activatedResLoan _ _ _ _ _ v, hv, h =>
      Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.1 h
  | .cyclicResLoan _ _ _ _ _ _ _ v, hv, h =>
      Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.2.2.2.1 h
  | .box v, hv, h => Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv h
  | .adt _ _ _ none _ vs _ _ _, hv, h =>
      ⟨BC.LftDead.eq_none_of_liveOpt hv.1 h.1,
        Values.AnchorsHidden.of_anchorsDead_valid (vs := vs) hv.2 h.2⟩
  | .adt _ _ _ (some (_, _)) _ vs _ _ _, hv, h =>
      ⟨BC.LftDead.eq_none_of_liveOpt hv.2.2.2.1 h.1,
        Values.AnchorsHidden.of_anchorsDead_valid (vs := vs) hv.2.2.2.2 h.2⟩
  | .bot _ _, _, _ => trivial
  | .fnPtr .., _, _ => trivial
  | .ifThenElse _ _ v _ _, hv, h => Value.AnchorsHidden.of_anchorsDead_valid (v := v) hv.1 h

theorem Values.AnchorsHidden.of_anchorsDead_valid {K : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes K vs → Values.AnchorsDead K vs →
      Values.AnchorsHidden vs
  | [], _, _ => trivial
  | _ :: _, hv, h =>
      ⟨Value.AnchorsHidden.of_anchorsDead_valid hv.1 h.1,
        Values.AnchorsHidden.of_anchorsDead_valid hv.2 h.2⟩
end

/-- Under valid lifetimes, the value-level form gives the context-free one. -/
theorem Value.PmbAnchorsHidden.contentsHidden {K : BC.LftCtx} {v : Value}
    (h : Value.PmbAnchorsHidden K v) (hval : v.AllValidLifetimes K) : v.PmbContentsHidden := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr
  have hpv := Value.AllValidLifetimes.read hval hr
  have hα : ¬ BC.LftDead K (some α₀) := fun hd => BC.LftDead.some_iff.mp hd hpv.1
  exact Value.AnchorsHidden.of_anchorsDead_valid hpv.2.2.2.2.2 (h Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα)

/-- The context-free form gives the value-level form in every context. -/
theorem Value.PmbContentsHidden.pmbAnchorsHidden {K : BC.LftCtx} {v : Value}
    (h : v.PmbContentsHidden) : Value.PmbAnchorsHidden K v :=
  fun Q ℓ α₀ β τ_p_0 τ_p τ_c u hr _ => (h Q ℓ α₀ β τ_p_0 τ_p τ_c u hr).anchorsDead

/-- **Under valid lifetimes, `Env.PmbAnchorsHidden` does not depend on the context**: the
    initial lifetime of every pinned borrow is live, and the fold anchors are valid, so dead
    anchors are empty. Hence every step that only changes `Γ` (Reorg-Equiv, Reorg-FreshLifetime,
    Reorg-AddConstraint, the killed context of Reorg-EndLifetimes) keeps it. -/
theorem Env.PmbAnchorsHidden.of_valid {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PmbAnchorsHidden Γ Ω) (hval : Env.AllValidLifetimes Γ Ω)
    (hb : Ω'.bindings = Ω.bindings) : Env.PmbAnchorsHidden Γ' Ω' := by
  refine Env.pmbAnchorsHidden_iff.mpr fun b v hm => ?_
  rw [hb] at hm
  exact ((Env.pmbAnchorsHidden_iff.mp h b v hm).contentsHidden (hval _ hm)).pmbAnchorsHidden

/-- `Env.PmbAnchorsHidden` in every context, from the context-free form of every binding. -/
theorem Env.PmbAnchorsHidden.of_contentsHidden {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ b v, (b, v) ∈ Ω.bindings → v.PmbContentsHidden) : Env.PmbAnchorsHidden Γ Ω :=
  Env.pmbAnchorsHidden_iff.mpr fun b v hm => (h b v hm).pmbAnchorsHidden

/-- The context-free form of every binding, under valid lifetimes. -/
theorem Env.PmbAnchorsHidden.contentsHidden {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PmbAnchorsHidden Γ Ω) (hval : Env.AllValidLifetimes Γ Ω) :
    ∀ b v, (b, v) ∈ Ω.bindings → v.PmbContentsHidden :=
  fun b v hm => (Env.pmbAnchorsHidden_iff.mp h b v hm).contentsHidden (hval _ hm)

end BorrowCheck.LLBCA

end
