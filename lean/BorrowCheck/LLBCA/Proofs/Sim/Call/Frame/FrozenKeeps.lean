module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.LLBCA.Proofs.Reorganization

/-!
# Frozen lifetimes and their orderings persist along an evaluation

Every rule of LLBCα keeps the frozen lifetimes of its context and every ordering derivable
between two of them: the context only grows (Reorg-FreshLifetime, Reorg-AddConstraint,
Reorg-Unfold, Eval-Match, the loop rules), is renamed away from the frozen lifetimes
(Reorg-CollapseLifetimes, Reorg-SubstLifetimes), or loses lifetimes no frozen lifetime is below
(Reorg-EndLifetimes by `no_outlive_frozen`, Reorg-Fold and Reorg-Forget-MutableBorrow by the
lifetimes they hide taking part in no nontrivial constraint), and a call returns to the
caller's context. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx LftLe LftDead LftLive)
open Classical

/-- Proof-only: `Γ'` keeps the frozen lifetimes of `Γ` and the orderings between them. -/
def KeepsFrozen (Γ Γ' : LftCtx) : Prop :=
  (∀ a ∈ Γ.frozen, a ∈ Γ'.frozen) ∧
  ∀ a b, a ∈ Γ.frozen → b ∈ Γ.frozen → LftLe Γ (some a) (some b) → LftLe Γ' (some a) (some b)

theorem KeepsFrozen.refl (Γ : LftCtx) : KeepsFrozen Γ Γ :=
  ⟨fun _ h => h, fun _ _ _ _ h => h⟩

theorem KeepsFrozen.trans {Γ Γ' Γ'' : LftCtx} (h₁ : KeepsFrozen Γ Γ')
    (h₂ : KeepsFrozen Γ' Γ'') : KeepsFrozen Γ Γ'' :=
  ⟨fun a ha => h₂.1 a (h₁.1 a ha),
    fun a b ha hb h => h₂.2 a b (h₁.1 a ha) (h₁.1 b hb) (h₁.2 a b ha hb h)⟩

theorem KeepsFrozen.of_le {Γ Γ' : LftCtx} (h : Γ.Le Γ') : KeepsFrozen Γ Γ' :=
  ⟨h.2.1, fun _ _ _ _ hab => h.2.2 _ _ hab⟩

/-- A derivation from a lifetime satisfying an upward-closed property `P` excluding deadness
    transfers along `f`, given the stored constraints with a shorter side satisfying `P`. -/
theorem lftLe_transfer {Γ Γ' : LftCtx} (P : Option Lifetime → Prop)
    (f : Option Lifetime → Option Lifetime)
    (hP : ∀ {x y}, P x → LftLe Γ x y → P y)
    (hd : ∀ {x}, P x → ¬ LftDead Γ x)
    (hc : ∀ c ∈ Γ.constraints, P (some c.shorter) →
      LftLe Γ' (f (some c.shorter)) (f (some c.longer)))
    {x y : Option Lifetime} (h : LftLe Γ x y) (hx : P x) : LftLe Γ' (f x) (f y) := by
  induction h with
  | refl heq => exact .reflOld (congrArg f heq)
  | assum hm => exact hc _ hm hx
  | trans h₁ _ ih₁ ih₂ => exact .trans (ih₁ hx) (ih₂ (hP hx h₁))
  | deadLe hdd => exact absurd hdd (hd hx)

theorem KeepsFrozen.frozen_not_dead {Γ : LftCtx} {a : Lifetime} (ha : a ∈ Γ.frozen) :
    ¬ LftDead Γ (some a) :=
  fun hd => hd.not_live (Γ.frozenLive ha)

/-- Keeping the stored constraints, the frozen set and the live lifetimes keeps the frozen
    orderings. -/
theorem KeepsFrozen.of_constraints {Γ Γ' : LftCtx}
    (hf : ∀ a ∈ Γ.frozen, a ∈ Γ'.frozen)
    (hc : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer)) :
    KeepsFrozen Γ Γ' := by
  refine ⟨hf, fun a b ha _ h => ?_⟩
  exact lftLe_transfer (Γ' := Γ') (fun x => ¬ LftDead Γ x) id
    (fun hx hxy hy => hx (hy.leDead hxy)) id (fun c hc' _ => hc c hc') h (KeepsFrozen.frozen_not_dead ha)

/-- Killing lifetimes no frozen lifetime is below keeps the frozen orderings. -/
theorem KeepsFrozen.killSet {Γ : LftCtx} {A : Finset Lifetime}
    (hA : ∀ a ∈ Γ.frozen, ¬ ∃ γ ∈ A, LftLe Γ (some a) (some γ)) :
    KeepsFrozen Γ (Γ.kill A) := by
  refine ⟨fun a ha => Finset.mem_filter.mpr ⟨ha, hA a ha⟩, fun a b ha _ h => ?_⟩
  refine lftLe_transfer (Γ' := Γ.kill A)
    (fun x => ¬ LftDead Γ x ∧ ¬ ∃ γ ∈ A, LftLe Γ x (some γ)) id
    (fun hx hxy => ⟨fun hy => hx.1 (hy.leDead hxy),
      fun ⟨γ, hγ, hyγ⟩ => hx.2 ⟨γ, hγ, .trans hxy hyγ⟩⟩)
    (fun hx => hx.1) (fun c hc hx => ?_) h ⟨KeepsFrozen.frozen_not_dead ha, hA a ha⟩
  refine .assum (Finset.mem_filter.mpr ⟨hc, ?_⟩)
  rintro ⟨γ, hγ, hle | hle⟩
  · exact hx.2 ⟨γ, hγ, hle⟩
  · exact hx.2 ⟨γ, hγ, .trans (.assum hc) hle⟩

theorem KeepsFrozen.endLifetimes {Γ : LftCtx} {A : Finset Lifetime}
    (h : BC.NoOutliveFrozen Γ A) : KeepsFrozen Γ (Γ.kill A) :=
  KeepsFrozen.killSet fun a ha => (Finset.mem_filter.mp (h a ha)).2

/-- A lifetime in no nontrivial constraint is below only itself and dead lifetimes. -/
theorem lftLe_unconstrained {Γ : LftCtx} {γ : Lifetime}
    (hγ : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ γ)
    {x : Option Lifetime} (h : LftLe Γ x (some γ)) : x = some γ ∨ LftDead Γ x := by
  have key : ∀ {x y : Option Lifetime}, LftLe Γ x y → y = some γ → x = some γ ∨ LftDead Γ x := by
    intro x y h
    induction h with
    | refl heq => exact fun hy => .inl (heq.trans hy)
    | @assum a b hm =>
        intro hy
        by_cases hab : a = b
        · subst hab
          exact .inl hy
        · exact absurd (Option.some.inj hy) (hγ _ hm hab)
    | trans h₁ _ ih₁ ih₂ =>
        intro hy
        rcases ih₂ hy with hm | hm
        · exact ih₁ hm
        · exact .inr (hm.leDead h₁)
    | deadLe hd => exact fun _ => .inr hd
  exact key h rfl

/-- Killing non-frozen lifetimes in no nontrivial incoming constraint keeps the frozen orderings
    (Reorg-Fold, Reorg-Forget-MutableBorrow). -/
theorem KeepsFrozen.killSet_unconstrained {Γ : LftCtx} {A : Finset Lifetime}
    (hfr : A ∩ Γ.frozen = ∅)
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ A) :
    KeepsFrozen Γ (Γ.kill A) := by
  refine KeepsFrozen.killSet fun a ha ⟨γ, hγ, hle⟩ => ?_
  rcases lftLe_unconstrained (fun c hm hne he => hc c hm hne (he ▸ hγ)) hle with he | hd
  · cases he
    have : a ∈ A ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hγ, ha⟩
    rw [hfr] at this
    exact Finset.notMem_empty a this
  · exact KeepsFrozen.frozen_not_dead ha hd

/-- Extending `Γ` with constraints whose longer endpoints are live keeps the frozen orderings. -/
theorem KeepsFrozen.extendConstraints {Γ : LftCtx} {C : Finset BC.LftConstraint}
    (hCl : ∀ c ∈ C, c.longer ∈ Γ.live) :
    KeepsFrozen Γ (Γ.extendConstraints C) := by
  unfold BC.LftCtx.extendConstraints
  rw [BC.LftCtx.extend_eq_killSet]
  let Cs := C.toList.map (fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint))
  have hk : Γ.extendKilled [] Cs = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hdC, rfl⟩ := List.mem_map.mp hc'
    have hdl : d.longer ∈ (Γ.extendPre [] Cs).live :=
      (BC.LftCtx.mem_extendPre_live).mpr (.inl (hCl d (Finset.mem_toList.mp hdC)))
    exact hd.not_live hdl
  have h1 : KeepsFrozen Γ (Γ.extendPre [] Cs) :=
    KeepsFrozen.of_constraints (fun _ ha => ha)
      (fun _ hc => .assum (Finset.mem_union_left _ hc))
  have h2 : KeepsFrozen (Γ.extendPre [] Cs) ((Γ.extendPre [] Cs).kill (Γ.extendKilled [] Cs)) := by
    rw [hk]
    exact KeepsFrozen.killSet fun _ _ ⟨γ, hγ, _⟩ => Finset.notMem_empty γ hγ
  exact h1.trans h2

/-- Extending `Γ` with fresh lifetimes `γs` and upward constraints `U` starting in `γs`
    (`extendUp`, Reorg-Unfold / Eval-Match) keeps the frozen orderings. -/
theorem KeepsFrozen.extendUp {Γ : LftCtx} {γs : List Lifetime} {U : Finset BC.LftConstraint}
    (hfresh : ∀ γ ∈ γs, γ ∉ Γ.live)
    (hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset) :
    KeepsFrozen Γ (extendUp Γ γs U) := by
  unfold BorrowCheck.LLBCA.extendUp
  rw [BC.LftCtx.extend_eq_killSet]
  let Cs := U.toList.map (fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint))
  have h1 : KeepsFrozen Γ (Γ.extendPre γs Cs) :=
    KeepsFrozen.of_constraints (fun _ ha => ha)
      (fun _ hc => .assum (Finset.mem_union_left _ hc))
  have hstay : ∀ {a b : Option Lifetime}, LftLe (Γ.extendPre γs Cs) a b →
      ∀ x, a = some x → x ∈ Γ.live → ∃ y, b = some y ∧ y ∈ Γ.live := by
    intro a b hle
    induction hle with
    | refl heq =>
        intro x hx hxl
        exact ⟨x, heq.symm.trans hx, hxl⟩
    | @assum u v hm =>
        intro x hx hxl
        cases hx
        rcases BC.LftCtx.mem_extendPre_constraints hm with hΓ | ⟨⟨c', hc', hs, _⟩, _⟩
        · exact ⟨v, rfl, (Γ.liveValid _ hΓ).2⟩
        · obtain ⟨d, hdU, rfl⟩ := List.mem_map.mp hc'
          have hux : u = d.shorter := (Option.some.inj hs).symm
          exact absurd hxl (hfresh u (List.mem_toFinset.mp (hux ▸ hU d (Finset.mem_toList.mp hdU))))
    | trans _ _ ih₁ ih₂ =>
        intro x hx hxl
        obtain ⟨m, hm, hml⟩ := ih₁ x hx hxl
        exact ih₂ m hm hml
    | deadLe hd =>
        intro x hx hxl
        subst hx
        exact absurd (BC.LftCtx.mem_extendPre_live.mpr (.inl hxl)) hd.not_live
  have h2 : KeepsFrozen (Γ.extendPre γs Cs)
      ((Γ.extendPre γs Cs).kill (Γ.extendKilled γs Cs)) := by
    refine KeepsFrozen.killSet fun a ha ⟨γ, hγ, hle⟩ => ?_
    obtain ⟨_, c', hc', hs, _⟩ := BC.LftCtx.mem_extendKilled.mp hγ
    obtain ⟨d, hdU, rfl⟩ := List.mem_map.mp hc'
    have hγd : γ = d.shorter := (Option.some.inj hs).symm
    obtain ⟨y, hy, hyl⟩ := hstay hle a rfl (Γ.frozenLive ha)
    cases hy
    exact hfresh γ (List.mem_toFinset.mp (hγd ▸ hU d (Finset.mem_toList.mp hdU))) hyl
  exact h1.trans h2

/-- A call return (`Γ_out = Γ'.unfreezeTo Γ.frozen`) keeps `Γ`'s frozen lifetimes and their
    orderings, given `Γ.freeze.frozen ⊆ Γ'.frozen` and `LftLe` preservation on `Γ.freeze.live`. -/
theorem KeepsFrozen.of_callReturn {Γ Γ' : LftCtx}
    (hfrz : Γ.freeze.frozen ⊆ Γ'.frozen)
    (hle : ∀ α β : Lifetime, LftLive Γ.freeze α → LftLive Γ.freeze β →
      LftLe Γ.freeze (some α) (some β) → LftLe Γ' (some α) (some β)) :
    KeepsFrozen Γ (Γ'.unfreezeTo Γ.frozen) := by
  have htr : ∀ {K₁ K₂ : LftCtx}, K₁.live = K₂.live → K₁.constraints = K₂.constraints →
      ∀ {a b}, LftLe K₁ a b → LftLe K₂ a b := by
    intro K₁ K₂ hl hc a b h
    induction h with
    | refl heq => exact .reflOld heq
    | assum hm => exact .assum (hc ▸ hm)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        cases hd with
        | dead he hn => exact .deadLe (.dead he (hl ▸ hn))
        | emptyDead he => exact .deadLe (.emptyDead he)
  refine ⟨fun a ha => Finset.mem_inter.mpr ⟨hfrz (Finset.mem_union_right _ ha), ha⟩,
    fun a b ha hb hab => ?_⟩
  have hab₁ : LftLe Γ.freeze (some a) (some b) := htr (K₁ := Γ) (K₂ := Γ.freeze) rfl rfl hab
  have hab' : LftLe Γ' (some a) (some b) := hle a b (Γ.frozenLive ha) (Γ.frozenLive hb) hab₁
  exact htr (K₁ := Γ') (K₂ := Γ'.unfreezeTo Γ.frozen) rfl rfl hab'

/-- A renaming fixing the frozen lifetimes keeps the frozen orderings. -/
theorem KeepsFrozen.substLifetimes {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hfix : ∀ a ∈ Γ.frozen, σ a = a) : KeepsFrozen Γ (Γ.substLifetimes σ) := by
  refine ⟨fun a ha => Finset.mem_image.mpr ⟨a, ha, hfix a ha⟩, fun a b ha hb h => ?_⟩
  have h' := lftLe_transfer (Γ' := Γ.substLifetimes σ) (fun x => ¬ LftDead Γ x) (Option.map σ)
    (fun hx hxy hy => hx (hy.leDead hxy)) id
    (fun c hc _ => .assum (Finset.mem_image.mpr ⟨c, hc, rfl⟩)) h (KeepsFrozen.frozen_not_dead ha)
  simpa only [Option.map_some, hfix a ha, hfix b hb] using h'

theorem KeepsFrozen.extend_nil (Γ : LftCtx) (γs : List Lifetime) :
    KeepsFrozen Γ (Γ.extend γs []) :=
  KeepsFrozen.of_constraints (fun a ha => by simpa [LftCtx.extend, LftCtx.kill] using ha)
    (fun c hc => .assum (by simp [LftCtx.extend, LftCtx.kill, hc]))

theorem KeepsFrozen.addLive (Γ : LftCtx) (α : Lifetime) : KeepsFrozen Γ (Γ.addLive α) :=
  KeepsFrozen.of_constraints (fun _ ha => ha) (fun _ hc => .assum hc)

theorem KeepsFrozen.addConstraint {Γ : LftCtx} (c : BC.LftConstraint)
    (hα : c.shorter ∈ Γ.live) (hβ : c.longer ∈ Γ.live) :
    KeepsFrozen Γ (Γ.addConstraint c hα hβ) :=
  KeepsFrozen.of_constraints (fun _ ha => ha)
    (fun _ hc => .assum (Finset.mem_insert_of_mem hc))

private theorem fresh_not_live {n : Nat} {γs : List Lifetime} {Γ : LftCtx} {S : Finset Lifetime}
    (hfr : BC.Fresh n γs (Γ.lifetimes ∪ S)) : ∀ γ ∈ γs, γ ∉ Γ.live := by
  intro γ hγ hlive
  have hm : γ ∈ γs.toFinset ∩ (Γ.lifetimes ∪ S) :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ,
      Finset.mem_union_left _ (Finset.mem_union_left _ hlive)⟩
  rw [hfr.2.2] at hm
  exact Finset.notMem_empty γ hm

theorem DirectReorg.keepsFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : KeepsFrozen Γ Γ' := by
  cases h with
  | equiv hle _ _ => exact KeepsFrozen.of_le hle
  | freshLifetime _ hΓ _ => subst hΓ; exact KeepsFrozen.addLive _ _
  | addConstraint hα hβ hΓ _ => subst hΓ; exact KeepsFrozen.addConstraint ⟨_, _⟩ hα hβ
  | collapseLifetimes _ _ hnot hfixed _ _ hΓ _ =>
      subst hΓ
      exact KeepsFrozen.substLifetimes fun a ha => hfixed a fun he => hnot (he ▸ ha)
  | substLifetimes _ hfixed hΓ _ => subst hΓ; exact KeepsFrozen.substLifetimes hfixed
  | subtype hΓ _ _ => subst hΓ; exact KeepsFrozen.refl _
  | enlargeCyclicSets _ hΓ => subst hΓ; exact KeepsFrozen.refl _
  | endLifetimes hg _ hΓ _ _ _ _ => subst hΓ; exact KeepsFrozen.endLifetimes hg
  | freshSymbolic _ _ _ _ hΓ => subst hΓ; exact KeepsFrozen.refl _
  | addIfThenElseTrue _ _ _ _ _ _ hΓ => subst hΓ; exact KeepsFrozen.refl _
  | addIfThenElseFalse _ _ _ _ _ _ hΓ => subst hΓ; exact KeepsFrozen.refl _
  | fold _ _ _ hfr hc _ _ _ _ hΓ => subst hΓ; exact KeepsFrozen.killSet_unconstrained hfr hc
  | unfold _ _ _ _ hfr _ hU hΓ _ _ =>
      subst hΓ hU
      exact KeepsFrozen.extendUp (fresh_not_live hfr)
        (fun c hc => (Finset.mem_filter.mp hc).2)
  | forgetMutBorrow _ _ _ hH _ _ _ _ _ _ _ _ hfr _ hc _ _ hU _ hΓ =>
      subst hΓ hH hU
      refine (KeepsFrozen.killSet_unconstrained hfr hc).trans (KeepsFrozen.extendConstraints ?_)
      intro c hcC
      obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hcC
      obtain ⟨hdm, _, hne⟩ := Finset.mem_filter.mp hdU
      refine Finset.mem_filter.mpr ⟨(Γ.liveValid d hdm).2, ?_⟩
      rintro ⟨γ, hγH, hle⟩
      rcases lftLe_unconstrained (fun c' hm hne' he => hc c' hm hne' (he ▸ hγH)) hle with he | hd
      · cases he
        exact hc d hdm (Ne.symm hne) hγH
      · exact hd.not_live (Γ.liveValid d hdm).2
  | renameHidden _ _ _ hΓ _ => subst hΓ; exact KeepsFrozen.refl _
  | endDeadShrBorrow _ _ hΓ => subst hΓ; exact KeepsFrozen.refl _
  | pinDeadMutBorrow _ _ _ hΓ => subst hΓ; exact KeepsFrozen.refl _

theorem Reorg.keepsFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') : KeepsFrozen Γ Γ' := by
  have key : ∀ s t : LftCtx × Env,
      Relation.ReflTransGen (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
        KeepsFrozen s.1 t.1 := by
    intro s t hst
    induction hst with
    | refl => exact KeepsFrozen.refl _
    | tail _ hstep ih => exact ih.trans (DirectReorg.keepsFrozen hstep)
  exact key _ _ h.toRTG

/-- A lifted outcome keeps the context of the lifted one. -/
theorem Outcome.lift_state {o : Outcome} {r : BC.Result} {Γ' : LftCtx} {Ω' : Env}
    (h : o.lift = some (.state r Γ' Ω')) : ∃ r₀ Ω₀, o = .state r₀ Γ' Ω₀ := by
  cases o with
  | outOfFuel => cases h
  | abort => cases h
  | state r₀ Γ₀ Ω₀ =>
      cases r₀ with
      | unit => cases h
      | «return» => cases h; exact ⟨_, _, rfl⟩
      | «break» m =>
          cases m with
          | zero => cases h; exact ⟨_, _, rfl⟩
          | succ m => cases h; exact ⟨_, _, rfl⟩
      | «continue» m =>
          cases m with
          | zero => cases h
          | succ m => cases h; exact ⟨_, _, rfl⟩

private theorem EvalStmt.keepsFrozen_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : EvalStmt D Δ Γ Ω n s o) :
    ∀ r Γ' Ω', o = .state r Γ' Ω' → KeepsFrozen Γ Γ' := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ _ _ _ o _ => ∀ r Γ' Ω', o = .state r Γ' Ω' → KeepsFrozen Γ Γ')
    (motive_2 := fun Γ _ _ _ o _ => ∀ r Γ' Ω', o = .state r Γ' Ω' → KeepsFrozen Γ Γ')
  case abort =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
  case nop =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
      exact KeepsFrozen.refl _
  case «return» =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
      exact KeepsFrozen.refl _
  case «break» =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
      exact KeepsFrozen.refl _
  case «continue» =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
      exact KeepsFrozen.refl _
  case assign =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
      exact KeepsFrozen.refl _
  case assignAbort =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
  case free =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
      exact KeepsFrozen.refl _
  case switchBranch =>
      intros
      rename_i ih r Γ' Ω' he
      exact ih r Γ' Ω' he
  case switchFallback =>
      intros
      rename_i ih r Γ' Ω' he
      exact ih r Γ' Ω' he
  case switchSymbolic =>
      intros
      rename_i ih r Γ' Ω' he
      exact ih r Γ' Ω' he
  case «match» =>
      intros
      rename_i hfr _ hU hΓ _ _ _ _ _ ih r Γ' Ω' he
      subst hΓ hU
      exact (KeepsFrozen.extendUp (fresh_not_live hfr)
        (fun c hc => (Finset.mem_filter.mp hc).2)).trans (ih r Γ' Ω' he)
  case matchVariants =>
      intros
      rename_i ih r Γ' Ω' he
      exact ih r Γ' Ω' he
  case loopOutOfFuel =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
  case loopContinue =>
      intros
      rename_i hle _ _ _ _ _ ihb ihs r Γ' Ω' he
      exact ((KeepsFrozen.of_le hle).trans (ihb _ _ _ rfl)).trans (ihs r Γ' Ω' he)
  case loopExit =>
      intros
      rename_i hle _ _ _ hlift _ ih r Γ' Ω' he
      subst he
      obtain ⟨r₀, Ω₀, ho⟩ := Outcome.lift_state hlift
      exact (KeepsFrozen.of_le hle).trans (ih r₀ Γ' Ω₀ ho)
  case callOutOfFuel =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
  case callBodyReturn =>
      intros
      rename_i hΓ₁ _ _ _ _ hΓfrz hΓle hΓout _ _ _ _ _ _ _ _ _ _ _ _ _ ho _ _ _ r Γ' Ω' he
      rw [ho] at he
      cases he
      subst hΓ₁ hΓout
      exact KeepsFrozen.of_callReturn hΓfrz hΓle
  case callBodyStop =>
      intros
      rename_i hstop _ _ r Γ' Ω' he
      rw [he] at hstop
      simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
  case callPtrOutOfFuel =>
      intros
      rename_i ho r Γ' Ω' he
      rw [ho] at he
      cases he
  case callPtrBodyReturn =>
      intros
      rename_i hr₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΓ₁ _ _ _ _ hΓfrz hΓle hΓout _ _ _ _ _ _ _ _ _ _ _ _ _ hr₁ ho _ _ _ r Γ' Ω' he
      rw [ho] at he
      cases he
      subst hΓ₁ hΓout
      exact ((Reorg.keepsFrozen hr₀).trans (KeepsFrozen.of_callReturn hΓfrz hΓle)).trans
        (Reorg.keepsFrozen hr₁)
  case callPtrBodyStop =>
      intros
      rename_i hstop _ _ r Γ' Ω' he
      rw [he] at hstop
      simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
  case empty =>
      intros
      rename_i hr ho r Γ' Ω' he
      rw [ho] at he
      cases he
      exact Reorg.keepsFrozen hr
  case seqContinue =>
      intros
      rename_i hr _ _ ihs ihb r Γ' Ω' he
      exact ((Reorg.keepsFrozen hr).trans (ihs _ _ _ rfl)).trans (ihb r Γ' Ω' he)
  case seqExit =>
      intros
      rename_i hr _ _ ihs r Γ' Ω' he
      exact (Reorg.keepsFrozen hr).trans (ihs r Γ' Ω' he)

/-- **The frozen lifetimes and their orderings persist along a statement.** -/
theorem EvalStmt.keepsFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {n : Nat} {s : BC.Statement} {r : BC.Result} (h : EvalStmt D Δ Γ Ω n s (.state r Γ' Ω')) :
    KeepsFrozen Γ Γ' :=
  EvalStmt.keepsFrozen_aux h r Γ' Ω' rfl

private theorem EvalBlock.keepsFrozen_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {n : Nat}
    (b : BC.Block) :
    ∀ {Γ : LftCtx} {Ω : Env} {o : Outcome}, EvalBlock D Δ Γ Ω n b o →
      ∀ r Γ' Ω', o = .state r Γ' Ω' → KeepsFrozen Γ Γ' := by
  induction b with
  | nil =>
      intro Γ Ω o h r Γ' Ω' he
      cases h with
      | empty _ hr ho =>
          rw [ho] at he
          cases he
          exact Reorg.keepsFrozen hr
      | seqContinue hb => cases hb
      | seqExit hb => cases hb
  | cons s tail ih =>
      intro Γ Ω o h r Γ' Ω' he
      cases h with
      | empty hb => cases hb
      | seqContinue hb hr hs ht =>
          injection hb with hs' ht'
          subst hs' ht'
          exact ((Reorg.keepsFrozen hr).trans (EvalStmt.keepsFrozen hs)).trans (ih ht r Γ' Ω' he)
      | seqExit hb hr hs _ =>
          injection hb with hs' ht'
          subst hs' ht' he
          exact (Reorg.keepsFrozen hr).trans (EvalStmt.keepsFrozen hs)

/-- **The frozen lifetimes and their orderings persist along a block.** -/
theorem EvalBlock.keepsFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {n : Nat} {b : BC.Block} {r : BC.Result} (h : EvalBlock D Δ Γ Ω n b (.state r Γ' Ω')) :
    KeepsFrozen Γ Γ' :=
  EvalBlock.keepsFrozen_aux b h r Γ' Ω' rfl

end BorrowCheck.LLBCA.Call

end
