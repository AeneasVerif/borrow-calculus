module

public import BorrowCheck.LLBCA.Proofs.Typing.PinAlias
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.ExtEquivTypes
public import BorrowCheck.BC.Proofs.FreshBelowExtend

/-!
# Rebinding the steps of a pinned relation

A step of a pinned relation (`doc/Proofs/llbca.typ`, § Basic) binds an arbitrary set `X`, which
may contain a lifetime that a later use of the step needs not forbidden: the lifetime `μ` of its
own mode `shared-exists(μ)` (carrying the step to a weakening, `BC.ExtSubtype.mono_gen_rp`, needs
the mode lifetime not forbidden), or the lifetime `α` of a mutable borrow under which the step
is lifted (ExtSubtype-MutableBorrow-Exists). Such a step is *rebound*: it is renamed along the
swap of the offending lifetime `x` with a fresh lifetime `g`, taken in a context where `g` is an
alias of `x` (or where both are dead), and its mode is relaxed back to the original one
(`Pin.step_rebind`); the renamed endpoints are related to the original ones by steps binding
nothing (`Pin.equiv_step`). Along a whole pinned relation, the fresh lifetimes are added to the
aliases of the relation (`Pin.AliasRel.normalize`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

open BorrowCheck.BC (LftLe LftDead LftLive LftEq)

/-! ### Rebinding a step -/

/-- **Lifting a step** binding `X` in `⟨Θ, X, ∅⟩`, in a shared mode, to a context `T` weakening
    `Θ` extended with fresh live lifetimes, when the mode lifetime is not bound. -/
theorem Pin.step_lift (hD : D.WellFormed) {Δ : TyVarCtx} {Θ T : BC.LftCtx}
    {X : Finset Lifetime} {m : BC.ExtSubtypeMode} {a b : BC.Value} (hsh : m.IsShared)
    (ls : List Lifetime)
    (hls : ∀ f ∈ ls, f ∉ Θ.lifetimes ∧ f ∉ X ∧ f ∉ a.allLifetimes ∧ f ∉ b.allLifetimes ∧
      f ∉ m.lifetimes)
    (hle : BC.Ctx.Le (Θ.extend ls []) T) (hok : BC.ExtSubtypeMode.ModeOk ⟨T, X, ∅⟩ m)
    (hwa : a.WellFormed D Δ.toBC) (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ m a b) :
    BC.ExtSubtype D Δ.toBC ⟨T, X, ∅⟩ ∅ m a b :=
  Pin.step_mono hD hle (Or.inl hsh) hok hwa (h.wf_fwd hD hwa)
    (Pin.step_addLives ls (fun f hf => ⟨(hls f hf).1, (hls f hf).2.1, (hls f hf).2.2.1,
      (hls f hf).2.2.2.1, Pin.mode_avoid (hls f hf).2.2.2.2,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) h)

/-- A context renamed along a permutation sending every lifetime to an equivalent one in `T`
    is weakened by `T` when the original context is. -/
theorem Pin.ctxLe_substLifetimes {Θ T : BC.LftCtx} (σ : Equiv.Perm Lifetime)
    (hle : BC.Ctx.Le Θ T) (hσ : ∀ y, LftEq T (some y) (some (σ y))) :
    BC.Ctx.Le (Θ.substLifetimes σ) T := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    exact ((hσ c₀.shorter).2.trans (hle.1 c₀ hc₀)).trans (hσ c₀.longer).1
  · have hx' : ¬ LftLive Θ (σ.symm x) := fun hl => hx (by
      change x ∈ Θ.live.image σ
      exact Finset.mem_image.mpr ⟨σ.symm x, hl, σ.apply_symm_apply x⟩)
    have hd := hle.2 _ hx'
    have he := hσ (σ.symm x)
    rw [σ.apply_symm_apply] at he
    exact Pin.dead_of_le_dead he.2 hd

/-- The mode of a step renamed along a permutation sending every lifetime to an equivalent one
    relaxes to the original mode. -/
theorem Pin.relax_substLifetimes {T : BC.LftCtx} (σ : Equiv.Perm Lifetime)
    (hσ : ∀ y, LftEq T (some y) (some (σ y))) (m : BC.ExtSubtypeMode) :
    BC.ExtSubtypeMode.Relax T (m.substLifetimes σ) m := by
  cases m with
  | regular => exact BC.ExtSubtypeMode.Relax.refl _
  | fnptr => exact BC.ExtSubtypeMode.Relax.refl _
  | sharedStrict => exact BC.ExtSubtypeMode.Relax.refl _
  | sharedExists r =>
    refine Or.inr (Or.inr ⟨r.map σ, r, rfl, rfl, ?_⟩)
    rcases r with _ | y
    · exact ⟨.refl rfl, .refl rfl⟩
    · exact ⟨(hσ y).2, (hσ y).1⟩

/-- **Rebinding a step**: a step binding `X` in `⟨Θ, X, ∅⟩`, in a shared mode `m`, renamed
    along a permutation `σ` sending every lifetime to an equivalent one in `T`, holds in
    `⟨T, σ(X), ∅⟩` in the mode `m` itself, when `T` weakens `Θ` extended with fresh live
    lifetimes and the lifetime of `m` is not in `σ(X)`. The fresh lifetimes are first made live
    (`ExtSubtype.addLive_fresh`), the step is renamed (`ExtSubtype.substLifetimes`), then carried
    to `T` with its renamed mode relaxed back to `m` (`ExtSubtype.mono_gen_rp`). -/
theorem Pin.step_rebind (hD : D.WellFormed) {Δ : TyVarCtx} {Θ T : BC.LftCtx}
    {X : Finset Lifetime} {m : BC.ExtSubtypeMode} {a b : BC.Value} (hsh : m.IsShared)
    (ls : List Lifetime) (σ : Equiv.Perm Lifetime)
    (hls : ∀ f ∈ ls, f ∉ Θ.lifetimes ∧ f ∉ X ∧ f ∉ a.allLifetimes ∧ f ∉ b.allLifetimes ∧
      f ∉ m.lifetimes)
    (hle : BC.Ctx.Le (Θ.extend ls []) T) (hσ : ∀ y, LftEq T (some y) (some (σ y)))
    (hok : BC.ExtSubtypeMode.ModeOk ⟨T, X.image σ, ∅⟩ m)
    (hwa : a.WellFormed D Δ.toBC) (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ m a b) :
    BC.ExtSubtype D Δ.toBC ⟨T, X.image σ, ∅⟩ ∅ m (a.substLifetimes σ) (b.substLifetimes σ) := by
  have hwb := h.wf_fwd hD hwa
  have h₁ := Pin.step_addLives ls (fun f hf => ⟨(hls f hf).1, (hls f hf).2.1,
    (hls f hf).2.2.1, (hls f hf).2.2.2.1, Pin.mode_avoid (hls f hf).2.2.2.2,
    fun _ h => absurd h (Finset.notMem_empty _)⟩) h
  have h₂ := Pin.ext_step_rename σ (by simp [BC.LftSet.lifetimes]) h₁
  have hle' := Pin.ctxLe_substLifetimes σ hle hσ
  exact (BC.ExtSubtype.mono_gen_rp.1 h₂ hD (BC.Value.WellFormed.substLifetimesR σ hwa)
    (BC.Value.WellFormed.substLifetimesR σ hwb) ⟨T, X.image σ, ∅⟩ ∅ m
    ⟨hle', subset_rfl, subset_rfl, subset_rfl, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
    (Or.inl hsh) (fun _ hβ => Or.inl hβ)
    (Pin.relax_substLifetimes σ hσ m) hok).1

/-- **The renamed endpoints of a rebound step**: a type and its renaming along a permutation
    sending every lifetime to an equivalent one are related, both ways, by steps binding
    nothing (`ExtSubtype.of_mapOpt_equiv`). -/
theorem Pin.equiv_step (hD : D.WellFormed) {Δ : TyVarCtx} {T : BC.LftCtx}
    (σ : Equiv.Perm Lifetime) (hσ : ∀ y, LftEq T (some y) (some (σ y)))
    (m : BC.ExtSubtypeMode) {a : BC.Value} (hwa : a.WellFormed D Δ.toBC) :
    BC.ExtSubtype D Δ.toBC ⟨T, ∅, ∅⟩ ∅ m a (a.substLifetimes σ) ∧
      BC.ExtSubtype D Δ.toBC ⟨T, ∅, ∅⟩ ∅ m (a.substLifetimes σ) a := by
  have hnf0 : ∀ α : Option Lifetime, BC.ExtLftCtx.NotForbidden ⟨T, ∅, ∅⟩ α := by
    intro α x _ hx
    simp [BC.ExtLftCtx.forbidden] at hx
  have hequiv : BC.ExtLftCtx.EquivOn ⟨T, ∅, ∅⟩ a.lifetimes (fun x => x) (Option.map σ) := by
    intro x hx
    refine ⟨?_, hnf0 _, hnf0 _⟩
    rcases hx with rfl | ⟨y, -, rfl⟩
    case inl => exact ⟨.refl rfl, .refl rfl⟩
    case inr => exact hσ y
  refine ⟨?_, ?_⟩
  · have := BC.ExtSubtype.of_mapOpt_equiv hD a hwa ⟨T, ∅, ∅⟩ ∅ m _ _ rfl hequiv
    rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at this
  · have := BC.ExtSubtype.of_mapOpt_equiv hD a hwa ⟨T, ∅, ∅⟩ ∅ m _ _ rfl hequiv.symm
    rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at this

/-- The swap of two equivalent lifetimes sends every lifetime to an equivalent one. -/
theorem Pin.lftEq_swap {T : BC.LftCtx} {x g : Lifetime} (h : LftEq T (some x) (some g)) :
    ∀ y, LftEq T (some y) (some (Equiv.swap x g y)) := by
  intro y
  by_cases hyx : y = x
  case pos =>
    subst hyx
    rw [Equiv.swap_apply_left]
    exact h
  case neg =>
    by_cases hyg : y = g
    case pos =>
      subst hyg
      rw [Equiv.swap_apply_right]
      exact ⟨h.2, h.1⟩
    case neg =>
      rw [Equiv.swap_apply_of_ne_of_ne hyx hyg]
      exact ⟨.refl rfl, .refl rfl⟩

/-- An alias context extended with fresh live lifetimes is weakened by an alias context with
    more aliases, the new ones among the fresh lifetimes. -/
theorem Pin.aliasLft_extend_le {Γ : BC.LftCtx} {fs κs fs' κs' ls : List Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ.live) (hκ' : ∀ κ ∈ κs', κ ∈ Γ.live)
    (hzip : ∀ p ∈ fs.zip κs, p ∈ fs'.zip κs') (hlive : ∀ f ∈ fs', f ∈ fs ∨ f ∈ ls) :
    BC.Ctx.Le ((Pin.aliasLft Γ fs κs).extend ls []) (Pin.aliasLft Γ fs' κs') := by
  have hc := Pin.extend_nil_components (Pin.aliasLft Γ fs κs) ls
  refine BC.Ctx.Le.of_subset (fun c hc' => ?_) (fun x hx => .mem fun hl => hx ?_)
  · rw [hc.2.2] at hc'
    rcases (Pin.mem_aliasLft_constraints hκ).mp hc' with h | ⟨p, hp, he⟩
    · exact (Pin.mem_aliasLft_constraints hκ').mpr (Or.inl h)
    · exact (Pin.mem_aliasLft_constraints hκ').mpr (Or.inr ⟨p, hzip p hp, he⟩)
  · change x ∈ (Pin.aliasLft Γ fs' κs').live at hl
    change x ∈ ((Pin.aliasLft Γ fs κs).extend ls []).live
    rw [Pin.aliasLft_live hκ'] at hl
    rw [hc.1, Pin.aliasLft_live hκ]
    simp only [Finset.mem_union, List.mem_toFinset] at hl ⊢
    rcases hl with hl | hl
    · exact Or.inl (Or.inl hl)
    · rcases hlive x hl with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- An alias of an alias context, paired with its aliased lifetime. -/
theorem Pin.exists_pair {fs κs : List Lifetime} (hlen : fs.length = κs.length) {f : Lifetime}
    (hf : f ∈ fs) : ∃ κ, κ ∈ κs ∧ (f, κ) ∈ fs.zip κs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hi' : i < κs.length := hlen ▸ hi
  refine ⟨κs[i], List.getElem_mem hi', ?_⟩
  have hz : i < (fs.zip κs).length := by simp [List.length_zip, hi, hi']
  have := List.getElem_mem hz
  rwa [List.getElem_zip] at this

/-- An alias is equivalent to its aliased lifetime in the alias context. -/
theorem Pin.aliasLft_lftEq {Γ : BC.LftCtx} {fs κs : List Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ.live) {f κ : Lifetime} (hp : (f, κ) ∈ fs.zip κs) :
    LftEq (Pin.aliasLft Γ fs κs) (some f) (some κ) :=
  ⟨.assum ((Pin.mem_aliasLft_constraints hκ).mpr (Or.inr ⟨(f, κ), hp, Or.inl rfl⟩)),
    .assum ((Pin.mem_aliasLft_constraints hκ).mpr (Or.inr ⟨(f, κ), hp, Or.inr rfl⟩))⟩

/-! ### Normalizing a pinned relation -/

/-- Lean-only: a step over `⟨Θ, X, ∅⟩` in a mode satisfying `M`, whose bound set, mode lifetime
    and endpoints lie in `B`. Proof-only. -/
def Pin.BStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (M : BC.ExtSubtypeMode → Prop)
    (B : Finset Lifetime) (x y : BC.Value) : Prop :=
  ∃ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode), M m' ∧
    X ∪ m'.lifetimes ∪ x.allLifetimes ∪ y.allLifetimes ⊆ B ∧
    BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ m' x y

/-- Lean-only: a step as `Pin.BStep` from a well-formed source, whose bound set satisfies `Q`
    (with its mode). Proof-only. -/
def Pin.NStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (M : BC.ExtSubtypeMode → Prop)
    (Q : Finset Lifetime → BC.ExtSubtypeMode → Prop) (B : Finset Lifetime) (x y : BC.Value) :
    Prop :=
  ∃ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode), M m' ∧ Q X m' ∧
    X ∪ m'.lifetimes ∪ x.allLifetimes ∪ y.allLifetimes ⊆ B ∧ x.WellFormed D Δ.toBC ∧
    BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ m' x y

/-- Lean-only: a step over `⟨Θ, X, ∅⟩` in a mode satisfying `M`, from a well-formed source,
    whose bound set satisfies `Q` (with its mode). Proof-only. -/
def Pin.QStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (M : BC.ExtSubtypeMode → Prop)
    (Q : Finset Lifetime → BC.ExtSubtypeMode → Prop) (x y : BC.Value) : Prop :=
  ∃ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode), M m' ∧ Q X m' ∧ x.WellFormed D Δ.toBC ∧
    BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ m' x y

theorem Pin.BStep.mono {Δ : TyVarCtx} {Θ : BC.LftCtx} {M : BC.ExtSubtypeMode → Prop}
    {B B' : Finset Lifetime} (hB : B ⊆ B') {x y : BC.Value} (h : Pin.BStep D Δ Θ M B x y) :
    Pin.BStep D Δ Θ M B' x y := by
  obtain ⟨X, m', hm, hb, hs⟩ := h
  exact ⟨X, m', hm, hb.trans hB, hs⟩

theorem Pin.NStep.mono {Δ : TyVarCtx} {Θ : BC.LftCtx} {M : BC.ExtSubtypeMode → Prop}
    {Q : Finset Lifetime → BC.ExtSubtypeMode → Prop}
    {B B' : Finset Lifetime} (hB : B ⊆ B') {x y : BC.Value} (h : Pin.NStep D Δ Θ M Q B x y) :
    Pin.NStep D Δ Θ M Q B' x y := by
  obtain ⟨X, m', hm, hq, hb, hw, hs⟩ := h
  exact ⟨X, m', hm, hq, hb.trans hB, hw, hs⟩

/-- A chain of a smaller relation is a chain of a larger one. -/
theorem Pin.rtg_mono {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact .refl
  | tail _ h' ih => exact ih.tail (h _ _ h')

/-- The steps of an alias chain have a common bound. -/
theorem Pin.StepsM.bounded {Δ : TyVarCtx} {Γ : BC.LftCtx} {fs κs : List Lifetime}
    {M : BC.ExtSubtypeMode → Prop} {a b : BC.Value}
    (h : Relation.ReflTransGen (Pin.StepM D Δ (.ext Γ) (Pin.aliasCtx (.ext Γ) fs κs) ∅ M) a b) :
    ∃ B, Relation.ReflTransGen (Pin.BStep D Δ (Pin.aliasLft Γ fs κs) M B) a b := by
  induction h with
  | refl => exact ⟨∅, .refl⟩
  | @tail y z _ hs ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨X, m', hm, hX⟩ := hs
    rw [Pin.ext_ctx] at hX
    refine ⟨B ∪ (X ∪ m'.lifetimes ∪ y.allLifetimes ∪ z.allLifetimes), ?_⟩
    exact (Pin.rtg_mono (fun _ _ h => Pin.BStep.mono Finset.subset_union_left h) hB).tail
      ⟨X, m', hm, Finset.subset_union_right, hX⟩

/-- **Lifting a chain of normalized steps** to a context weakening its own extended with fresh
    live lifetimes. -/
theorem Pin.NSteps.lift (hD : D.WellFormed) {Δ : TyVarCtx} {T T' : BC.LftCtx}
    {M : BC.ExtSubtypeMode → Prop} (hsh : ∀ m', M m' → m'.IsShared)
    {Q : Finset Lifetime → BC.ExtSubtypeMode → Prop}
    (hQok : ∀ X m', Q X m' → ∀ x ∈ m'.lifetimes, x ∉ X) {B : Finset Lifetime}
    (ls : List Lifetime) (hls : ∀ f ∈ ls, f ∉ T.lifetimes ∧ f ∉ B)
    (hle : BC.Ctx.Le (T.extend ls []) T') {c b : BC.Value}
    (h : Relation.ReflTransGen (Pin.NStep D Δ T M Q B) c b) :
    Relation.ReflTransGen (Pin.NStep D Δ T' M Q B) c b := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hs ih =>
    obtain ⟨X, m', hm, hq, hb, hw, hX⟩ := hs
    have hfs : ∀ f ∈ ls, f ∉ T.lifetimes ∧ f ∉ X ∧ f ∉ y.allLifetimes ∧ f ∉ z.allLifetimes ∧
        f ∉ m'.lifetimes := by
      intro f hf
      have h₁ := (hls f hf).2
      refine ⟨(hls f hf).1, fun h => h₁ (hb ?_), fun h => h₁ (hb ?_), fun h => h₁ (hb ?_),
        fun h => h₁ (hb ?_)⟩
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    exact ih.tail ⟨X, m', hm, hq, hb, hw, Pin.step_lift hD (hsh m' hm) ls hfs hle
      (fun r hr a ha hmem => hQok X m' hq a (BC.ExtSubtypeMode.mem_lifetimes (hr ▸ ha ▸ rfl))
        (by simpa [BC.ExtLftCtx.forbidden] using hmem)) hw hX⟩

/-- The mode lifetime outside the bound set gives a mode which is not forbidden. -/
theorem Pin.modeOk_of {T : BC.LftCtx} {X : Finset Lifetime} {m : BC.ExtSubtypeMode}
    (h : ∀ x ∈ m.lifetimes, x ∉ X) : BC.ExtSubtypeMode.ModeOk ⟨T, X, ∅⟩ m :=
  fun _ hr a ha hmem => h a (BC.ExtSubtypeMode.mem_lifetimes (hr ▸ ha ▸ rfl))
    (by simpa [BC.ExtLftCtx.forbidden] using hmem)

/-- **A rebound step as a chain of normalized steps**: the step from `c` to `d` binding `X` in
    `⟨Θ, X, ∅⟩` is replaced by the step from `σ(c)` to `σ(d)` binding `σ(X)` in `T`
    (`Pin.step_rebind`), preceded and followed by steps binding nothing relating the endpoints
    to their renamings (`Pin.equiv_step`). -/
theorem Pin.rebind_chain (hD : D.WellFormed) {Δ : TyVarCtx} {Θ T : BC.LftCtx}
    {M : BC.ExtSubtypeMode → Prop} (hsh : ∀ m', M m' → m'.IsShared)
    {Q : Finset Lifetime → BC.ExtSubtypeMode → Prop}
    (hQok : ∀ X m', Q X m' → ∀ x ∈ m'.lifetimes, x ∉ X) (hQ0 : ∀ m', M m' → Q ∅ m')
    {X : Finset Lifetime} {m' : BC.ExtSubtypeMode} {c d : BC.Value} (hm : M m')
    (ls : List Lifetime) (σ : Equiv.Perm Lifetime)
    (hls : ∀ f ∈ ls, f ∉ Θ.lifetimes ∧ f ∉ X ∧ f ∉ c.allLifetimes ∧ f ∉ d.allLifetimes ∧
      f ∉ m'.lifetimes)
    (hle : BC.Ctx.Le (Θ.extend ls []) T) (hσ : ∀ y, LftEq T (some y) (some (σ y)))
    (hQσ : Q (X.image σ) m') {B : Finset Lifetime}
    (hB : ∀ y ∈ X ∪ m'.lifetimes ∪ c.allLifetimes ∪ d.allLifetimes, y ∈ B ∧ σ y ∈ B)
    (hwc : c.WellFormed D Δ.toBC) (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ m' c d) :
    Relation.ReflTransGen (Pin.NStep D Δ T M Q B) c d := by
  have hwd := h.wf_fwd hD hwc
  have hmid := Pin.step_rebind hD (hsh m' hm) ls σ hls hle hσ
    (Pin.modeOk_of (hQok _ m' hQσ)) hwc h
  have he₁ := (Pin.equiv_step hD σ hσ m' hwc).1
  have he₂ := (Pin.equiv_step hD σ hσ m' hwd).2
  have hBm : m'.lifetimes ⊆ B := fun y hy => (hB y (by simp [hy])).1
  have hBc : c.allLifetimes ⊆ B := fun y hy => (hB y (by simp [hy])).1
  have hBd : d.allLifetimes ⊆ B := fun y hy => (hB y (by simp [hy])).1
  have hBσc : (c.substLifetimes σ).allLifetimes ⊆ B := by
    rw [BC.Value.allLifetimes_substLifetimes]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (hB z (by simp [hz])).2
  have hBσd : (d.substLifetimes σ).allLifetimes ⊆ B := by
    rw [BC.Value.allLifetimes_substLifetimes]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (hB z (by simp [hz])).2
  have hBX : X.image σ ⊆ B := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (hB z (by simp [hz])).2
  refine Relation.ReflTransGen.head ⟨∅, m', hm, hQ0 m' hm,
    Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset _) hBm)
      hBc) hBσc, hwc, he₁⟩ (Relation.ReflTransGen.head ⟨X.image σ, m', hm, hQσ,
    Finset.union_subset (Finset.union_subset (Finset.union_subset hBX hBm) hBσc) hBσd,
    BC.Value.WellFormed.substLifetimesR σ hwc, hmid⟩ (Relation.ReflTransGen.single
    ⟨∅, m', hm, hQ0 m' hm, Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.empty_subset _) hBm) hBσd) hBd, BC.Value.WellFormed.substLifetimesR σ hwd, he₂⟩))

/-- **Normalizing a bounded chain** over the alias context of `fs₀`/`κs₀`: every step whose bound
    set fails `Q` is rebound along the swap of the lifetime chosen by `hsel` with a fresh one,
    taken as a new alias of the live lifetime the chosen one is equivalent to (or left dead when
    the chosen lifetime is dead). The new aliases `G` (of `K`) are prepended to `fs₀`; the fresh
    lifetimes `E` avoid a given set `A`. -/
theorem Pin.normalize_aux (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {fs₀ κs₀ : List Lifetime} (hlen₀ : fs₀.length = κs₀.length)
    (hκ₀ : ∀ κ ∈ κs₀, κ ∈ Γ.live)
    {M : BC.ExtSubtypeMode → Prop} (hsh : ∀ m', M m' → m'.IsShared)
    {Q : Finset Lifetime → BC.ExtSubtypeMode → Prop}
    (hQok : ∀ X m', Q X m' → ∀ x ∈ m'.lifetimes, x ∉ X) (hQ0 : ∀ m', M m' → Q ∅ m')
    (hsel : ∀ X m', M m' → ¬ Q X m' → ∃ x ∈ X, ∀ g, g ∉ X → Q (X.image (Equiv.swap x g)) m')
    {S : Finset Lifetime} {c b : BC.Value}
    (h : Relation.ReflTransGen (Pin.BStep D Δ (Pin.aliasLft Γ fs₀ κs₀) M S) c b) :
    c.WellFormed D Δ.toBC → ∀ A : Finset Lifetime,
    ∃ (G K : List Lifetime) (E : Finset Lifetime), G.length = K.length ∧ G.Nodup ∧
      (∀ g ∈ G, g ∈ E) ∧ (∀ e ∈ E, e ∉ A ∧ e ∉ S ∧ e ∉ Γ.live ∧ e ∉ fs₀) ∧
      (∀ k ∈ K, k ∈ Γ.live) ∧
      Relation.ReflTransGen (Pin.NStep D Δ (Pin.aliasLft Γ (G ++ fs₀) (K ++ κs₀)) M Q (S ∪ E))
        c b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ A
    exact ⟨[], [], ∅, rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h List.not_mem_nil, .refl⟩
  | @head c d hcd _ ih =>
    intro hwc A
    obtain ⟨X, m', hm, hB, hstep⟩ := hcd
    have hwd := hstep.wf_fwd hD hwc
    have hΘ : ∀ x, x ∈ (Pin.aliasLft Γ fs₀ κs₀).lifetimes ↔ x ∈ Γ.live ∨ x ∈ fs₀ := by
      intro x
      rw [BC.LftCtx.mem_lifetimes_iff_live, Pin.aliasLft_live hκ₀, Finset.mem_union,
        List.mem_toFinset]
    have hBS : ∀ y, y ∈ X ∪ m'.lifetimes ∪ c.allLifetimes ∪ d.allLifetimes → y ∈ S :=
      fun y hy => hB hy
    -- the lifting of the step into an alias context with the new aliases `ls ⊆ E`
    have hlsOf : ∀ (ls : List Lifetime) (E : Finset Lifetime),
        (∀ e ∈ E, e ∉ S ∧ e ∉ Γ.live ∧ e ∉ fs₀) → (∀ f ∈ ls, f ∈ E) →
        ∀ f ∈ ls, f ∉ (Pin.aliasLft Γ fs₀ κs₀).lifetimes ∧ f ∉ X ∧ f ∉ c.allLifetimes ∧
          f ∉ d.allLifetimes ∧ f ∉ m'.lifetimes := by
      intro ls E hE hlsE f hf
      have hfE := hE f (hlsE f hf)
      refine ⟨fun h => ((hΘ f).mp h).elim hfE.2.1 hfE.2.2, fun h => hfE.1 (hBS f ?_),
        fun h => hfE.1 (hBS f ?_), fun h => hfE.1 (hBS f ?_), fun h => hfE.1 (hBS f ?_)⟩
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    have hzip₀ : ∀ (G K : List Lifetime), G.length = K.length →
        ∀ p ∈ fs₀.zip κs₀, p ∈ (G ++ fs₀).zip (K ++ κs₀) := by
      intro G K hGK p hp
      rw [List.zip_append hGK]
      exact List.mem_append_right _ hp
    have hlive' : ∀ (K : List Lifetime), (∀ k ∈ K, k ∈ Γ.live) →
        ∀ k ∈ K ++ κs₀, k ∈ Γ.live := by
      intro K hK k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hK k hk
      · exact hκ₀ k hk
    have hfs' : ∀ (G : List Lifetime), ∀ f ∈ G ++ fs₀, f ∈ fs₀ ∨ f ∈ G := by
      intro G f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact Or.inr hf
      · exact Or.inl hf
    by_cases hq : Q X m'
    case pos =>
      obtain ⟨G, K, E, hGK, hGnd, hGE, hE, hK, hrest⟩ := ih hwd A
      have hle := Pin.aliasLft_extend_le (ls := G) hκ₀ (hlive' K hK) (hzip₀ G K hGK) (hfs' G)
      have hs' := Pin.step_lift hD (hsh m' hm) G
        (hlsOf G E (fun e he => (hE e he).2) hGE) hle (Pin.modeOk_of (hQok X m' hq)) hwc hstep
      exact ⟨G, K, E, hGK, hGnd, hGE, hE, hK,
        .head ⟨X, m', hm, hq, hB.trans Finset.subset_union_left, hwc, hs'⟩ hrest⟩
    case neg =>
      obtain ⟨x, hxX, hxg⟩ := hsel X m' hm hq
      obtain ⟨g, hg⟩ := BC.Lifetime.exists_fresh (A ∪ S ∪ Γ.live ∪ fs₀.toFinset)
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hg
      obtain ⟨⟨⟨hgA, hgS⟩, hgΓ⟩, hgfs⟩ := hg
      obtain ⟨G, K, E, hGK, hGnd, hGE, hE, hK, hrest⟩ := ih hwd (insert g A)
      have hgE : g ∉ E := fun h => (hE g h).1 (Finset.mem_insert_self _ _)
      have hgG : g ∉ G := fun h => hgE (hGE g h)
      have hxS : x ∈ S := hBS x (by simp [hxX])
      have hgX : g ∉ X := fun h => hgS (hBS g (by simp [h]))
      have hQσ := hxg g hgX
      have hE' : ∀ e ∈ insert g E, e ∉ A ∧ e ∉ S ∧ e ∉ Γ.live ∧ e ∉ fs₀ := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨hgA, hgS, hgΓ, hgfs⟩
        · obtain ⟨h₁, h₂⟩ := hE e he
          exact ⟨fun h => h₁ (Finset.mem_insert_of_mem h), h₂⟩
      have hBσ : ∀ y ∈ X ∪ m'.lifetimes ∪ c.allLifetimes ∪ d.allLifetimes,
          y ∈ S ∪ insert g E ∧ Equiv.swap x g y ∈ S ∪ insert g E := by
        intro y hy
        have hyS := hBS y hy
        refine ⟨Finset.mem_union_left _ hyS, ?_⟩
        by_cases hyx : y = x
        case pos =>
          subst hyx
          rw [Equiv.swap_apply_left]
          exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        case neg =>
          have hyg : y ≠ g := fun h => hgS (h ▸ hyS)
          rw [Equiv.swap_apply_of_ne_of_ne hyx hyg]
          exact Finset.mem_union_left _ hyS
      have hrestE : ∀ (T : BC.LftCtx), Relation.ReflTransGen (Pin.NStep D Δ T M Q (S ∪ E)) d b →
          Relation.ReflTransGen (Pin.NStep D Δ T M Q (S ∪ insert g E)) d b :=
        fun _ hr => Pin.rtg_mono (fun _ _ h => Pin.NStep.mono
          (Finset.union_subset_union_right (Finset.subset_insert _ _)) h) hr
      have hcase : (∃ κ, κ ∈ Γ.live ∧ (x = κ ∨ (x, κ) ∈ fs₀.zip κs₀)) ∨
          (x ∉ Γ.live ∧ x ∉ fs₀) := by
        by_cases hxl : x ∈ Γ.live
        case pos => exact Or.inl ⟨x, hxl, Or.inl rfl⟩
        case neg =>
          by_cases hxf : x ∈ fs₀
          case pos =>
            obtain ⟨κ, hκm, hp⟩ := Pin.exists_pair hlen₀ hxf
            exact Or.inl ⟨κ, hκ₀ κ hκm, Or.inr hp⟩
          case neg => exact Or.inr ⟨hxl, hxf⟩
      rcases hcase with ⟨κ, hκ, hxκ⟩ | ⟨hxΓ, hxfs⟩
      case inl =>
        -- `x` is equivalent to the live `κ`: `g` becomes a new alias of `κ`
        have hK' : ∀ k ∈ (κ :: K) ++ κs₀, k ∈ Γ.live := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hκ
          · exact hlive' K hK k hk
        have hGK' : (g :: G).length = (κ :: K).length := by simp [hGK]
        have hzipT : ∀ p ∈ (G ++ fs₀).zip (K ++ κs₀),
            p ∈ ((g :: G) ++ fs₀).zip ((κ :: K) ++ κs₀) := by
          intro p hp
          simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
          exact Or.inr hp
        have hliveT : ∀ f ∈ (g :: G) ++ fs₀, f ∈ G ++ fs₀ ∨ f ∈ [g] := by
          intro f hf
          rcases List.mem_cons.mp (List.cons_append ▸ hf) with rfl | hf
          · exact Or.inr (List.mem_singleton_self _)
          · exact Or.inl hf
        have hgT : g ∉ (Pin.aliasLft Γ (G ++ fs₀) (K ++ κs₀)).lifetimes ∧ g ∉ S ∪ E := by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [BC.LftCtx.mem_lifetimes_iff_live, Pin.aliasLft_live (hlive' K hK),
              Finset.mem_union, List.mem_toFinset, List.mem_append] at h
            rcases h with h | h | h
            · exact hgΓ h
            · exact hgG h
            · exact hgfs h
          · rcases Finset.mem_union.mp h with h | h
            · exact hgS h
            · exact hgE h
        have hrest' := hrestE _ (Pin.NSteps.lift hD hsh hQok [g]
          (fun f hf => (List.mem_singleton.mp hf) ▸ hgT)
          (Pin.aliasLft_extend_le (hlive' K hK) hK' hzipT hliveT) hrest)
        have hgκ : LftEq (Pin.aliasLft Γ ((g :: G) ++ fs₀) ((κ :: K) ++ κs₀)) (some g) (some κ) :=
          Pin.aliasLft_lftEq hK' (by simp only [List.cons_append, List.zip_cons_cons,
            List.mem_cons, true_or])
        have hxκ' : LftEq (Pin.aliasLft Γ ((g :: G) ++ fs₀) ((κ :: K) ++ κs₀)) (some x)
            (some κ) := by
          rcases hxκ with rfl | hp
          · exact ⟨.refl rfl, .refl rfl⟩
          · exact Pin.aliasLft_lftEq hK' (hzip₀ (g :: G) (κ :: K) hGK' _ hp)
        have hσ := Pin.lftEq_swap (x := x) (g := g) ⟨hxκ'.1.trans hgκ.2, hgκ.1.trans hxκ'.2⟩
        have hle' := Pin.aliasLft_extend_le (ls := g :: G) hκ₀ hK' (hzip₀ (g :: G) (κ :: K) hGK')
          (hfs' (g :: G))
        have hGE' : ∀ f ∈ g :: G, f ∈ insert g E := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hGE f hf)
        have hfirst := Pin.rebind_chain hD hsh hQok hQ0 hm (g :: G) (Equiv.swap x g)
          (hlsOf (g :: G) (insert g E) (fun e he => (hE' e he).2) hGE') hle' hσ hQσ hBσ hwc
          hstep
        exact ⟨g :: G, κ :: K, insert g E, hGK', List.nodup_cons.mpr ⟨hgG, hGnd⟩, hGE', hE',
          fun k hk => (List.mem_cons.mp hk).elim (fun h => h ▸ hκ) (hK k), hfirst.trans hrest'⟩
      case inr =>
        -- `x` is dead: so is the fresh `g`, and no alias is needed
        have hle := Pin.aliasLft_extend_le (ls := G) hκ₀ (hlive' K hK) (hzip₀ G K hGK) (hfs' G)
        have hnotLive : ∀ y, y ∉ Γ.live → y ∉ G → y ∉ fs₀ →
            LftDead (Pin.aliasLft Γ (G ++ fs₀) (K ++ κs₀)) (some y) := by
          intro y hyΓ hyG hyfs
          refine .mem fun hl => ?_
          change y ∈ (Pin.aliasLft Γ (G ++ fs₀) (K ++ κs₀)).live at hl
          rw [Pin.aliasLft_live (hlive' K hK), Finset.mem_union, List.mem_toFinset,
            List.mem_append] at hl
          rcases hl with hl | hl | hl
          · exact hyΓ hl
          · exact hyG hl
          · exact hyfs hl
        have hxG : x ∉ G := fun h => (hE x (hGE x h)).2.1 hxS
        have hσ := Pin.lftEq_swap (T := Pin.aliasLft Γ (G ++ fs₀) (K ++ κs₀)) (x := x) (g := g)
          ⟨.deadLe (hnotLive x hxΓ hxG hxfs), .deadLe (hnotLive g hgΓ hgG hgfs)⟩
        have hGE' : ∀ f ∈ G, f ∈ insert g E := fun f hf => Finset.mem_insert_of_mem (hGE f hf)
        have hfirst := Pin.rebind_chain hD hsh hQok hQ0 hm G (Equiv.swap x g)
          (hlsOf G (insert g E) (fun e he => (hE' e he).2) hGE') hle hσ hQσ hBσ hwc hstep
        exact ⟨G, K, insert g E, hGK, hGnd, hGE', hE', hK, hfirst.trans (hrestE _ hrest)⟩

/-- **Normalizing an alias chain** over `ext(Γ)`: an alias chain in a shared mode condition
    `M` is an alias chain (with more aliases, all outside a given set `A`) whose steps bind sets
    satisfying `Q`, as long as every failing step can be repaired by rebinding one of its bound
    lifetimes (`hsel`). -/
theorem Pin.AliasRel.normalize (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {M : BC.ExtSubtypeMode → Prop} (hM : Pin.ModeStable Γ M) (hsh : ∀ m', M m' → m'.IsShared)
    {Q : Finset Lifetime → BC.ExtSubtypeMode → Prop}
    (hQok : ∀ X m', Q X m' → ∀ x ∈ m'.lifetimes, x ∉ X) (hQ0 : ∀ m', M m' → Q ∅ m')
    (hsel : ∀ X m', M m' → ¬ Q X m' → ∃ x ∈ X, ∀ g, g ∉ X → Q (X.image (Equiv.swap x g)) m')
    {a b : BC.Value} (hwa : a.WellFormed D Δ.toBC)
    (h : Pin.AliasRel D Δ (.ext Γ) ∅ M a b) (A : Finset Lifetime) :
    ∃ fs κs, Pin.Aliases (.ext Γ) fs κs a b ∧ (∀ f ∈ fs, f ∉ A) ∧
      Relation.ReflTransGen (Pin.QStep D Δ (Pin.aliasLft Γ fs κs) M Q) a b := by
  obtain ⟨fs₀, κs₀, hA, hS, hc⟩ := h.rename_away hM A
  obtain ⟨S₀, hS₀⟩ := Pin.StepsM.bounded hc
  have hcS := Pin.rtg_mono (fun _ _ h => Pin.BStep.mono
    (Finset.subset_union_left (s₂ := a.allLifetimes ∪ b.allLifetimes)) h) hS₀
  obtain ⟨G, K, E, hGK, hGnd, hGE, hE, hK, hn⟩ :=
    Pin.normalize_aux hD hA.1 hA.2.2.2 hsh hQok hQ0 hsel hcS hwa A
  have hGfresh : ∀ g ∈ G, g ∉ A ∧ g ∉ Γ.lifetimes ∧ g ∉ a.allLifetimes ∧
      g ∉ b.allLifetimes ∧ g ∉ fs₀ := by
    intro g hg
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hE g (hGE g hg)
    refine ⟨h₁, fun h => h₃ ((BC.LftCtx.mem_lifetimes_iff_live _).mp h), fun h => h₂ ?_,
      fun h => h₂ ?_, h₄⟩
    · simp [h]
    · simp [h]
  refine ⟨G ++ fs₀, K ++ κs₀, ⟨by simp [hGK, hA.1], ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hGnd, hA.2.1, ?_⟩
    intro x hx y hy hxy
    exact (hGfresh x hx).2.2.2.2 (hxy ▸ hy)
  · intro f hf
    rw [BC.ExtLftCtx.lifetimes_ext]
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨-, h₂, h₃, h₄, -⟩ := hGfresh f hf
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨h₂, h₃⟩, h₄⟩
    · have := hA.2.2.1 f hf
      rwa [BC.ExtLftCtx.lifetimes_ext] at this
  · intro κ hκ
    rcases List.mem_append.mp hκ with hκ | hκ
    · exact hK κ hκ
    · exact hA.2.2.2 κ hκ
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (hGfresh f hf).1
    · exact hS f hf
  · exact Pin.rtg_mono (fun _ _ h => by
      obtain ⟨X, m', hm, hq, -, hw, hs⟩ := h
      exact ⟨X, m', hm, hq, hw, hs⟩) hn

/-- **Carrying a normalized chain to a one-way weakening**: the steps, whose mode lifetimes are
    not bound, are carried to the pruned alias context (`Pin.aliasLft_le_prune`) by
    `BC.ExtSubtype.mono_gen`. -/
theorem Pin.QSteps.mono (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ Γ') {fs κs : List Lifetime} (hfs : ∀ f ∈ fs, f ∉ Γ.lifetimes)
    (hκ : ∀ κ ∈ κs, κ ∈ Γ.live) (hnd : fs.Nodup)
    {M M' : BC.ExtSubtypeMode → Prop} (hMM : ∀ m', M m' → M' m')
    (hsh : ∀ m', M m' → m'.IsShared) {Q : Finset Lifetime → BC.ExtSubtypeMode → Prop}
    (hQok : ∀ X m', Q X m' → ∀ x ∈ m'.lifetimes, x ∉ X) {a b : BC.Value}
    (h : Relation.ReflTransGen (Pin.QStep D Δ (Pin.aliasLft Γ fs κs) M Q) a b) :
    Relation.ReflTransGen (Pin.QStep D Δ (Pin.aliasLft Γ' ((Pin.prune Γ' fs κs).map Prod.fst)
      ((Pin.prune Γ' fs κs).map Prod.snd)) M' Q) a b := by
  have hle' := Pin.aliasLft_le_prune hle hfs hκ hnd
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨X, m', hm, hq, hw, hX⟩ := hs
    exact ih.tail ⟨X, m', hMM m' hm, hq, hw, Pin.step_mono hD hle' (Or.inl (hsh m' hm))
      (Pin.modeOk_of (hQok X m' hq)) hw (hX.wf_fwd hD hw) hX⟩

/-- The lifetime of a mode is unique. -/
theorem Pin.mode_lifetimes_eq {m : BC.ExtSubtypeMode} {x y : Lifetime} (hx : x ∈ m.lifetimes)
    (hy : y ∈ m.lifetimes) : x = y := by
  cases m with
  | regular => simp [BC.ExtSubtypeMode.lifetimes] at hx
  | fnptr => simp [BC.ExtSubtypeMode.lifetimes] at hx
  | sharedStrict => simp [BC.ExtSubtypeMode.lifetimes] at hx
  | sharedExists r =>
    rcases r with _ | z
    · simp [BC.ExtSubtypeMode.lifetimes] at hx
    · simp only [BC.ExtSubtypeMode.lifetimes, Option.toList_some, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      rw [hx, hy]

/-- The selector of `Pin.AliasRel.normalize` for the mode condition alone: a step binding its
    mode lifetime rebinds it. -/
theorem Pin.modeSel (X : Finset Lifetime) (m' : BC.ExtSubtypeMode)
    (hq : ¬ ∀ x ∈ m'.lifetimes, x ∉ X) :
    ∃ x ∈ X, ∀ g, g ∉ X → ∀ y ∈ m'.lifetimes, y ∉ X.image (Equiv.swap x g) := by
  push Not at hq
  obtain ⟨x, hxm, hxX⟩ := hq
  refine ⟨x, hxX, fun g hgX y hy hyX => ?_⟩
  obtain rfl := Pin.mode_lifetimes_eq hy hxm
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyX
  have : z = g := by
    have := congrArg (Equiv.swap y g) hzy
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact this
  exact hgX (this ▸ hz)

/-- **An alias chain in a shared mode condition carried to a one-way weakening**: the chain is
    normalized so that no step binds its mode lifetime (`Pin.AliasRel.normalize`), then carried
    to the pruned alias context (`Pin.QSteps.mono`). -/
theorem Pin.AliasRel.mono_shared (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ Γ') {M M' : BC.ExtSubtypeMode → Prop} (hM : Pin.ModeStable Γ M)
    (hMM : ∀ m', M m' → M' m') (hsh : ∀ m', M m' → m'.IsShared) {a b : BC.Value}
    (hwa : a.WellFormed D Δ.toBC) (h : Pin.AliasRel D Δ (.ext Γ) ∅ M a b) :
    Pin.AliasRel D Δ (.ext Γ') ∅ M' a b := by
  have hQok : ∀ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode),
      (∀ x ∈ m'.lifetimes, x ∉ X) → ∀ x ∈ m'.lifetimes, x ∉ X := fun _ _ h => h
  obtain ⟨fs, κs, hA, -, hc⟩ := h.normalize hD hM hsh hQok
    (fun _ _ x _ => Finset.notMem_empty x) (fun X m' _ hq => Pin.modeSel X m' hq)
    hwa ∅
  have hfs : ∀ f ∈ fs, f ∉ Γ.lifetimes := by
    intro f hf hm
    refine hA.2.2.1 f hf ?_
    rw [BC.ExtLftCtx.lifetimes_ext]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
  have hc' := Pin.QSteps.mono hD hle hfs hA.2.2.2 hA.2.1 hMM hsh hQok hc
  set P := Pin.prune Γ' fs κs with hP
  have hP_sub : ∀ p ∈ P, p ∈ fs.zip κs := fun p hp => (List.mem_filter.mp hp).1
  have hPnd : (P.map Prod.fst).Nodup := by
    refine hA.2.1.sublist ?_
    have hfst : (fs.zip κs).map Prod.fst = fs := List.map_fst_zip (le_of_eq hA.1)
    rw [← hfst]
    exact List.filter_sublist.map _
  refine ⟨P.map Prod.fst, P.map Prod.snd, ⟨by simp only [List.length_map], hPnd,
    fun f hf hm => ?_, fun κ hκ => ?_⟩, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    refine hA.2.2.1 _ (List.of_mem_zip (hP_sub p hp)).1 ?_
    simp only [BC.ExtLftCtx.lifetimes_ext, Finset.mem_union] at hm ⊢
    rcases hm with (hm | hm) | hm
    · exact Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
        (hle.live_of (Pin.lifetimes_live _ hm)))))
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hκ
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · exact Pin.rtg_mono (fun _ _ h => by
      obtain ⟨X, m', hm, -, -, hs⟩ := h
      exact ⟨X, m', hm, by rw [Pin.ext_ctx]; exact hs⟩) hc'

/-- **A pinned relation in a shared mode carried to a one-way weakening.** -/
theorem Pin.mono_shared (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ Γ') {m : BC.ExtSubtypeMode} (hm : m.IsShared) {a b : BC.Value}
    (hwb : b.WellFormed D Δ.toBC) (h : Pin D Δ (.ext Γ) ∅ m a b) :
    Pin D Δ (.ext Γ') ∅ m a b :=
  Pin.iff.2 (Pin.AliasRel.mono_shared hD hle (Pin.StepMode.stable Γ m)
    (fun _ hm' => hm'.mono fun _ _ h => hle.lftLe h)
    (fun _ hm' => by
      rcases hm' with rfl | ⟨_, μ, -, rfl, -⟩
      · exact hm
      · exact Or.inr ⟨μ, rfl⟩)
    (h.wf_bwd hD hwb) (Pin.iff.1 h))

/-! ### Lifting a pinned relation under a mutable borrow -/

/-- **A pinned relation in `shared-strict` lifted under `&α^? mut (τ_p | ·)`** by
    ExtSubtype-MutableBorrow-Exists in `shared-exists(ρ^?)`: each step is lifted, its content
    in the crossed mode (`ExtSubtype.strict_to_shared`); the lifting needs `α^?` not bound, so
    the relation is first normalized to steps not binding `α^?` (`Pin.AliasRel.normalize`). -/
theorem Pin.mutBorrowExists_lift_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α ρ : Option Lifetime} {M : BC.ExtSubtypeMode → Prop} (hM : M (.sharedExists ρ))
    {τ_p a b : BC.Value} (hwa : a.WellFormed D Δ.toBC)
    (h : Pin D Δ (.ext Γ) ∅ .sharedStrict a b) :
    Pin.AliasRel D Δ (.ext Γ) ∅ M (.mutBorrow α τ_p a) (.mutBorrow α τ_p b) := by
  have hsh : ∀ m', Pin.StepMode (.ext Γ) .sharedStrict m' → m'.IsShared := by
    intro m' hm'
    rw [hm'.eq_sharedStrict]
    exact BC.ExtSubtypeMode.isShared_sharedStrict
  have hQok : ∀ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode),
      ((∀ x, α = some x → x ∉ X) ∧ ∀ x ∈ m'.lifetimes, x ∉ X) → ∀ x ∈ m'.lifetimes, x ∉ X :=
    fun _ _ h => h.2
  have hQ0 : ∀ m', Pin.StepMode (.ext Γ) .sharedStrict m' →
      (∀ x, α = some x → x ∉ (∅ : Finset Lifetime)) ∧ ∀ x ∈ m'.lifetimes, x ∉ (∅ : Finset Lifetime) :=
    fun _ _ => ⟨fun x _ => Finset.notMem_empty x, fun x _ => Finset.notMem_empty x⟩
  have hsel : ∀ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode),
      Pin.StepMode (.ext Γ) .sharedStrict m' →
      ¬ ((∀ x, α = some x → x ∉ X) ∧ ∀ x ∈ m'.lifetimes, x ∉ X) →
      ∃ x ∈ X, ∀ g, g ∉ X → (∀ y, α = some y → y ∉ X.image (Equiv.swap x g)) ∧
        ∀ y ∈ m'.lifetimes, y ∉ X.image (Equiv.swap x g) := by
    intro X m' hm' hq
    obtain rfl := hm'.eq_sharedStrict
    have hnone : ∀ (Y : Finset Lifetime), ∀ x ∈ BC.ExtSubtypeMode.sharedStrict.lifetimes,
        x ∉ Y := by
      intro Y x hx
      simp [BC.ExtSubtypeMode.lifetimes] at hx
    rcases α with _ | x
    case none =>
      exact absurd ⟨fun y hy => absurd hy (by simp), hnone X⟩ hq
    case some =>
      have hxX : x ∈ X := by
        by_contra hx
        refine hq ⟨fun y hy => ?_, hnone X⟩
        rw [Option.some.injEq] at hy
        exact hy ▸ hx
      refine ⟨x, hxX, fun g hgX => ⟨fun y hy hyX => ?_, hnone _⟩⟩
      rw [Option.some.injEq] at hy
      subst hy
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyX
      have : z = g := by
        have := congrArg (Equiv.swap x g) hzy
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact this
      exact hgX (this ▸ hz)
  obtain ⟨fs, κs, hA, hfA, hc⟩ := Pin.AliasRel.normalize hD (Pin.StepMode.stable Γ _) hsh hQok
    hQ0 hsel hwa (Pin.iff.1 h) (α.toFinset ∪ τ_p.allLifetimes)
  refine ⟨fs, κs, ⟨hA.1, hA.2.1, fun f hf => ?_, hA.2.2.2⟩, ?_⟩
  · have h1 := hA.2.2.1 f hf
    have h2 := hfA f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at h1 ⊢
    simp only [Finset.mem_union, Option.mem_toFinset, not_or] at h1 h2
    simp only [BC.Value.allLifetimes, Finset.mem_union, not_or]
    refine ⟨⟨h1.1.1, ⟨?_, h2.2⟩, h1.1.2⟩, ⟨?_, h2.2⟩, h1.2⟩
    · rcases α with _ | x
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
      · simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ⊢
        simpa [eq_comm] using h2.1
    · rcases α with _ | x
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
      · simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ⊢
        simpa [eq_comm] using h2.1
  · clear hA hfA h
    induction hc with
    | refl => exact .refl
    | tail _ hs ih =>
      obtain ⟨X, m', hm', ⟨hαX, -⟩, -, hX⟩ := hs
      obtain rfl := hm'.eq_sharedStrict
      have hnf : BC.ExtLftCtx.NotForbidden ⟨Pin.aliasLft Γ fs κs, X, ∅⟩ α := by
        intro x hx hmem
        exact hαX x hx (by simpa [BC.ExtLftCtx.forbidden] using hmem)
      refine ih.tail ⟨X, .sharedExists ρ, hM, ?_⟩
      rw [Pin.ext_ctx]
      exact BC.ExtSubtype.mutBorrowExists rfl rfl rfl (BC.LftLe.refl rfl) ⟨hnf, hnf⟩
        (BC.Compat.refl rfl) (by
          rw [BC.LftSet.filterLe_empty]
          exact BC.ExtSubtype.strict_to_shared
            ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hX)

end BorrowCheck.LLBCA
