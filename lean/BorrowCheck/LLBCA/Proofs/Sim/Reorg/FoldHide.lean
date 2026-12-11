module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldEvidence
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRun
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldBlockerForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldExistsLink
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnonForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldSealLoanM30
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre


@[expose] public section

namespace BorrowCheck.LLBCA

/-- **(a) Policy P's pins before a hide.** Before Reorg-Fold hides `γ⃗`, every visible dead
    mutable borrow of the current frame whose initial lifetime is in `γ⃗` is pinned
    (Reorg-PinDeadMutableBorrow, premise from BC's `endable(Γ, Ω)`, dead clause `τ_c ≤ τ_p`);
    the pins keep `sim_inv` and the BC view. (`init_lfts` after the fold, (b), follows in
    `fold_hide_sim` from `Env.initLfts_avoid`.) -/
theorem fold_hide_pinsA {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {σ : SymbolicId → SymbolicId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ)) (A : Lifetime → Prop) :
    ∃ Ω₁, Reorg D Δ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ ∧
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Env.DeadVisiblePinnedP A Ω₁ ∧ Ω₁.hidden = Ω.hidden ∧
      (∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) ∧ Call.Env.FoldPassFramed Ω Ω₁ ∧
      Ω₁.outFrames = Ω.outFrames := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  exact fold_hide_pins_aux hh A _ Ω rfl hinv
    (Env.endable_toBC_of_withSymbols hinjective hwf.declsWf
      (fun q hq => ((hwf.bindingsWf q hq).weak hwf.declsWf).toBCWF) hend)

/-- `fold_hide_pinsA` for the lifetimes `γ⃗` (Policy P's pins of the visible dead borrows). -/
theorem fold_hide_pins {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {σ : SymbolicId → SymbolicId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ)) :
    ∃ Ω₁, Reorg D Δ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ ∧
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Env.DeadVisiblePinned γs Ω₁ := by
  obtain ⟨Ω₁, hr, hi, ht, hp, -, -, -⟩ := fold_hide_pinsA hinjective hh hinv hend (· ∈ γs)
  exact ⟨Ω₁, hr, hi, ht, hp⟩

/-- One lifetime of a hide is hidden alone in the same context. -/
theorem HideCtx.single {Γ : BC.LftCtx} {γs : List Lifetime} (h : HideCtx Γ γs) {γ : Lifetime}
    (hγ : γ ∈ γs) : HideCtx Γ [γ] where
  live := by
    intro x hx
    rw [List.mem_toFinset, List.mem_singleton] at hx
    subst hx
    exact h.live (List.mem_toFinset.mpr hγ)
  notFrozen := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    rw [List.mem_toFinset, List.mem_singleton] at hx₁
    subst hx₁
    have hm : x ∈ γs.toFinset ∩ Γ.frozen := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hx₂⟩
    rw [h.notFrozen] at hm
    simp at hm
  unconstrained := fun c hc hne => by
    obtain ⟨h₁, h₂⟩ := h.unc hγ c hc hne
    simpa using And.intro h₁ h₂

/-- A folded value does not lie strictly above a visible position. -/
theorem EnvRead.not_folded_above_visible {Ω : Env} {ρ : Path} {e : PathElem} {R : PathElems}
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hρ : EnvRead Ω ρ (.adt T n false αs τs υs ηs ζ φ)) (hvis : Ω.VisiblePath (ρ ++ (e :: R))) :
    False := by
  have h := ((hρ.visiblePath_append (e :: R)).mp hvis).2
  simp [Value.VisibleAlong] at h

/-- A position `π_f` from which a path below `π ++ [field k]` continues is `π` itself, below
    `π ++ [field k]`, or strictly above `π`. -/
theorem Path.split_below_field {π π_f : Path} {k : Nat} {S S' : PathElems} {e : PathElem}
    (hpos : π_f.pos = π.pos) (h : π.projs ++ .field k :: S = π_f.projs ++ e :: S') :
    (π_f = π ∧ e = .field k ∧ S' = S) ∨
    (∃ a : PathElems, π_f = π ++ (PathElem.field k :: a) ∧ S = a ++ e :: S') ∨
    (∃ (c : PathElem) (R : PathElems), π = π_f ++ (c :: R)) := by
  obtain ⟨p_f, P_f⟩ := π_f
  obtain ⟨p, P⟩ := π
  simp only at hpos h
  subst hpos
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil, List.nil_append, List.cons.injEq] at h1 h2
        subst h1
        exact .inl ⟨rfl, h2.1.symm, h2.2.symm⟩
    | cons a₀ a'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        subst h1
        exact .inr (.inl ⟨a'', rfl, rfl⟩)
  · cases c' with
    | nil =>
        simp only [List.append_nil, List.nil_append, List.cons.injEq] at h1 h2
        subst h1
        exact .inl ⟨rfl, h2.1, h2.2⟩
    | cons c₀ c'' =>
        subst h1
        exact .inr (.inr ⟨c₀, c'', rfl⟩)

/-- Two lists neither of which is a prefix of the other diverge after a common prefix. -/
theorem List.exists_diverge {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), ¬ l₁ <+: l₂ → ¬ l₂ <+: l₁ →
      ∃ (Q : List α) (e e' : α) (R R' : List α), e ≠ e' ∧ l₁ = Q ++ e :: R ∧ l₂ = Q ++ e' :: R'
  | [], _, h, _ => absurd (List.nil_prefix) h
  | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | a :: l₁, b :: l₂, h₁, h₂ => by
      by_cases hab : a = b
      · subst hab
        obtain ⟨Q, e, e', R, R', hne, rfl, rfl⟩ := List.exists_diverge l₁ l₂
          (fun h => h₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h => h₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        exact ⟨a :: Q, e, e', R, R', hne, rfl, rfl⟩
      · exact ⟨[], a, b, l₁, l₂, hab, rfl, rfl⟩

/-- A sibling of a visible child is visible: only tuples and constructor applications have
    several visible children. -/
theorem Value.visibleChildAt_of_sibling {v c c' : Value} {e e' : PathElem}
    (h' : v.visibleChildAt e' = some c') (h : v.childAt e = some c) (hne : e ≠ e') :
    v.visibleChildAt e = some c := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.childAt] at h
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i => simpa [Value.visibleChildAt, Value.childAt] using h
          | _ => simp [Value.childAt] at h
      | false => simp [Value.visibleChildAt] at h'
  | variants T n τs vs V =>
      by_cases hn : n < V.length
      · cases e with
        | field i => simpa [Value.visibleChildAt, Value.childAt, hn] using h
        | _ => simp [Value.childAt] at h
      · cases e' with
        | field j => simp [Value.visibleChildAt, hn] at h'
        | _ => simp [Value.visibleChildAt] at h'
  | mutBorrow | box =>
      cases e' with
      | deref =>
          cases e with
          | deref => exact absurd rfl hne
          | _ => simp [Value.childAt] at h
      | _ => simp [Value.visibleChildAt] at h'
  | fakeMutLoan | shrLoan =>
      cases e' with
      | loan =>
          cases e with
          | loan => exact absurd rfl hne
          | _ => simp [Value.childAt] at h
      | _ => simp [Value.visibleChildAt] at h'
  | resLoan res =>
      cases res with
      | true =>
          cases e' with
          | loan =>
              cases e with
              | loan => exact absurd rfl hne
              | _ => simp [Value.childAt] at h
          | _ => simp [Value.visibleChildAt] at h'
      | false => simp [Value.visibleChildAt] at h'
  | ifThenElse =>
      cases e' with
      | ifThenElse =>
          cases e with
          | ifThenElse => exact absurd rfl hne
          | _ => simp [Value.childAt] at h
      | _ => simp [Value.visibleChildAt] at h'
  | _ => simp [Value.visibleChildAt] at h'

/-- A path disjoint from a visible one leaves its spine at a visible value (or starts at another
    binding): the value there is visible, or is an anonymous binding. -/
theorem EnvRead.exists_offSpine {Ω : Env} {π π_b : Path} {x : Value}
    (hvisπ : Ω.VisiblePath π) (hd : Path.Disjoint π π_b) (hr : EnvRead Ω π_b x) :
    ∃ (Q R : PathElems) (c : Value), π_b.projs = Q ++ R ∧ EnvRead Ω ⟨π_b.pos, Q⟩ c ∧
      Read c R x ∧ Path.Disjoint π ⟨π_b.pos, Q⟩ ∧
      (Ω.VisiblePath ⟨π_b.pos, Q⟩ ∨ (Q = [] ∧ Ω.bindings[π_b.pos]? = some (.anon, c))) := by
  obtain ⟨pb, Pb⟩ := π_b
  obtain ⟨p, P⟩ := π
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω.lookup pb = some root ∧ Read root Pb x := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root' = root at hroot
  subst hroot
  have hroot : EnvRead Ω ⟨pb, []⟩ root' := .base hl (.base rfl rfl)
  by_cases hpos : pb = p
  · subst hpos
    have hne₁ : ¬ P <+: Pb := fun h => hd.1 ⟨rfl, h⟩
    have hne₂ : ¬ Pb <+: P := fun h => hd.2 ⟨rfl, h⟩
    obtain ⟨Q, e, e', R, R', hne, rfl, rfl⟩ := List.exists_diverge Pb P hne₂ hne₁
    obtain ⟨y, hy, hyR⟩ := Read.split hrd
    obtain ⟨c, hc, hcR⟩ := Read.cons_iff.mp hyR
    have hyEnv : EnvRead Ω ⟨pb, Q⟩ y := .base hl hy
    have hvisQ := (hyEnv.visiblePath_append (e' :: R')).mp hvisπ
    obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvisQ.2
    have hvc := Value.visibleChildAt_of_sibling hc' hc hne
    refine ⟨Q ++ [e], R, c, by simp, hyEnv.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩),
      hcR, ⟨fun ⟨_, hpre⟩ => ?_, fun ⟨_, hpre⟩ => ?_⟩, .inl ?_⟩
    · simp only at hpre
      have h := (List.prefix_append_right_inj Q).mp hpre
      obtain ⟨t, ht⟩ := h
      simp only [List.cons_append, List.cons.injEq] at ht
      exact hne ht.1.symm
    · simp only at hpre
      have h := (List.prefix_append_right_inj Q).mp hpre
      obtain ⟨t, ht⟩ := h
      simp only [List.cons_append, List.cons.injEq] at ht
      exact hne ht.1
    · exact (hyEnv.visiblePath_append [e]).mpr ⟨hvisQ.1,
        Value.visibleAlong_cons.mpr ⟨c, hvc, Value.visibleAlong_nil c⟩⟩
  · have hdis : Path.Disjoint ⟨p, P⟩ ⟨pb, []⟩ :=
      ⟨fun ⟨h, _⟩ => hpos h.symm, fun ⟨h, _⟩ => hpos h⟩
    cases b with
    | named x =>
        exact ⟨[], Pb, root', by simp, hroot, hrd, hdis, .inl ⟨x, root', hget, by
          simp [Value.VisibleAlong]⟩⟩
    | anon => exact ⟨[], Pb, root', by simp, hroot, hrd, hdis, .inr ⟨rfl, hget⟩⟩

/-- Extending by `X` then by `Y` is extending by any `Z` holding exactly `X` and `Y`. -/
private theorem BC.LftCtx.extend_nil_twice {K : BC.LftCtx} {X Y Z : List Lifetime}
    (h : ∀ a, a ∈ Z ↔ a ∈ X ∨ a ∈ Y) : (K.extend X []).extend Y [] = K.extend Z [] := by
  apply BC.LftCtx.ext
  · ext a
    rw [BC.LftCtx.extend_nil_live, BC.LftCtx.extend_nil_live, BC.LftCtx.extend_nil_live, h]
    exact or_assoc
  · rw [BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_nil_frozen]
  · ext c
    rw [BC.LftCtx.mem_extend_nil_constraints, BC.LftCtx.mem_extend_nil_constraints,
      BC.LftCtx.mem_extend_nil_constraints]

/-- **(c), the newly subject borrows.** The mutable borrows of `Ω'` that the hide makes subject
    to `frozen_kill_steps` without a transport from `Ω₁`: those inside the new folded value, and
    those of the current frame, outside it, whose initial lifetime is one of the hidden `γ⃗`. -/
theorem fold_hide_frozenKillSteps_new {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω₁ : Env} {σ : SymbolicId → SymbolicId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Env.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbolicIds σ))
    (hdvp : Env.DeadVisiblePinned γs Ω₁)
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {αs' : List (Option Lifetime)} {θ'₀ : BC.Ty} {υs : List Value} {Ω' : Env}
    (hrπ : EnvRead Ω₁ π (.adt T n true none τs υs [] none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some (αs', θ'₀)) τs' υs γs none false) Ω')
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) (hvisπ : Ω₁.VisiblePath π)
    (hcurπ : ¬ Ω₁.OutsideCurFrame π)
    (hviews : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∉ γs) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω' π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ Ω'.VisiblePath π_b)
    (hcond : α₀ ∈ Ω'.hidden ∨ (Ω'.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.kill γs.toFinset).frozen))
    (hfold : ¬ Ω'.InsideFoldedHidingChain π_b α₀)
    (hnew : (∃ S : PathElems, π_b = π ++ S) ∨
      (α₀ ∈ γs ∧ α₀ ∉ Ω₁.hidden ∧ ¬ Ω₁.OutsideCurFrame π_b))
    (hnP : α₀ ∈ Ω'.hidden → α₀ ∉ Env.prot (Γ.kill γs.toFinset) Ω')
    (hpass : Env.FoldPinnedOutside (Γ.kill γs.toFinset) Ω' π)
    (hcons' : ∀ b v, (b, v) ∈ Ω'.bindings → v.ConsHidesNothing) :
    (α = none ∨ Ω'.InsideFoldedNotHiding π_b α₀ →
      HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p) ∧
    (α ≠ none →
      HasType D Δ ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some α₀)) ∅ w τ_p) := by
  have hextK : (Γ.kill γs.toFinset).extend Ω'.hidden [] =
      (hideBase Γ γs).extend Ω₁.hidden [] := hh.kill_extend hmemH
  have hWK : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω₁) (Env.hctx (Γ.kill γs.toFinset) Ω') :=
    Env.hctx_le (by rw [hextK]; exact BC.Ctx.Le.refl _) fun _ _ h _ =>
      .inl (hw.anchors_sub hrπ (List.Subperm.refl _) _ h)
  have hEK : BC.Ctx.Le ((hideBase Γ γs).extend Ω₁.hidden []) (Env.hctx (Γ.kill γs.toFinset) Ω') := by
    rw [← hextK]; exact Env.extend_le_hctx _ _
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
    hcons ▸ hinv₁.core.wellFormedAndLive
  have hanon₁ : Env.AnonDroppable D Δ (Env.hctx (hideBase Γ γs) Ω₁) Ω₁ :=
    hcons ▸ hinv₁.core.anonDroppable
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  /- the borrow is inside the new folded value, or at a path disjoint from it, where it is
     read before the fold -/
  have hcases : (∃ k S υ, π_b = π ++ (.field k :: S) ∧ υs[k]? = some υ ∧
        Read υ S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
      (Path.Disjoint π π_b ∧ EnvRead Ω₁ π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
    rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ | ⟨S, hπ, -, -⟩
    · exact .inr ⟨hd, hr₀⟩
    · cases S with
      | nil => cases Read.det hRS (.base rfl rfl)
      | cons e S =>
          obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hRS
          cases e with
          | field k => exact .inl ⟨k, S, c, hS, by simpa [Value.childAt] using hc, hcS⟩
          | _ => simp [Value.childAt] at hc
    · have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
      rw [hπ] at hvis'
      exact absurd ((hr.visiblePath_append S).mp hvis').1 hnv
  -- before the fold, it is read at the same path, with the same visibility up to folded values
  have hr₁ : EnvRead Ω₁ π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (Ω'.VisiblePathUpToFolded π_b → Ω₁.VisiblePathUpToFolded π_b) := by
    rcases hcases with ⟨k, S, υ, rfl, hk, hυS⟩ | ⟨hd, hr₀⟩
    · have hc₁ : (Value.adt T n true none τs υs [] none false).childAt (.field k) = some υ := by
        simpa [Value.childAt] using hk
      refine ⟨?_, fun hv => ?_⟩
      · cases hrπ with
        | base hl hrd => exact .base hl (Read.append hrd (Read.cons_iff.mpr ⟨υ, hc₁, hυS⟩))
      · obtain ⟨hvπ, hvS⟩ := (hw.visiblePathUpToFolded_append (.field k :: S)).mp hv
        refine (hrπ.visiblePathUpToFolded_append (.field k :: S)).mpr ⟨hvπ, ?_⟩
        simpa [Value.VisibleAlongUpToFolded] using hvS
    · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
        hd.1 ⟨by rw [he]; rfl, by
          rw [he]
          exact List.prefix_append _ _⟩
      exact ⟨hr₀, (hw.visiblePathUpToFolded_iff π_b hqext).mp⟩
  /- the borrow lies in the current frame, so its initial lifetime is hidden by the fold or
     was hidden before -/
  have hcurb₀ : ¬ Ω₁.OutsideCurFrame π_b := by
    rcases hnew with ⟨S, rfl⟩ | ⟨-, -, h⟩
    · exact hcurπ
    · exact h
  have hαcase : α₀ ∈ γs ∨ α₀ ∈ Ω₁.hidden := by
    rcases hcond with hc | ⟨ho, -⟩
    · exact ((hmemH α₀).mp hc).symm
    · exfalso
      apply hcurb₀
      unfold Env.OutsideCurFrame at ho ⊢
      rwa [hw.curFrame_bindings_length] at ho
  by_cases hdone : Ω₁.ForgetRoute π_b ∨
      (∃ (k : Nat) (S : PathElems) (υ : Value), π_b = π ++ (PathElem.field k :: S) ∧
        υs[k]? = some υ ∧ (υ.VisibleAlong S ∨ α₀ ∉ γs ∨ α ≠ none)) ∨
      PathElem.var ∈ π_b.projs ∨
      (BC.LftDead (hideBase Γ γs) α ∧
        ∀ x ∈ Ω₁.hidden, x ∉ w.toBC.lifetimes ∧ x ∉ τ_p.lifetimes) ∨
      BC.LftDead ((hideBase Γ γs).extend Ω₁.hidden []) α ∨
      (Path.Disjoint π π_b ∧ ∀ x ∈ γs, x ∉ w.toBC.lifetimes ∧ x ∉ τ_p.lifetimes)
  swap
  · /- the live form inside a folded value not hiding `α₀` (the TC2 shape): the position is
       pinnable (F-7), so the pin pass left no live borrow there outside the new folded value -/
    have hIFNH : α ≠ none → Ω'.InsideFoldedNotHiding π_b α₀ → False := by
      intro hα hin
      have hh' : α₀ ∈ Ω'.hidden := (hmemH α₀).mpr (hαcase.symm)
      obtain ⟨S, hS⟩ := hpass π_b ℓ α₀ α τ_p_0 τ_p w hr
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh', hnP hh'⟩) hnv
        (hin.pinnable_of_not_exempt hcons' hfold)
      rcases hcases with ⟨k, S', υ, heq, hk, -⟩ | ⟨hd, -⟩
      · exact hdone (.inr (.inl ⟨k, S', υ, heq, hk, .inr (.inr hα)⟩))
      · exact hd.1 ⟨by rw [hS]; rfl, by rw [hS]; exact List.prefix_append _ _⟩
    /- The rows of `reports/bc3-fks-rows.md` not closed below: the killed form (TC-K) of a live
       borrow `MB(ℓ, γ, α, …)` with `γ ∈ γ⃗`, outside the new folded value, in the current frame,
       whose content or promise may mention the newly hidden `γ⃗`. Inside the new folded value a
       live borrow is routed (`hinside`). The killed form is the endable evidence below the value
       where the path leaves the spine of the fold, taken at the single lifetime `γ`
       (`HideCtx.single`): `kill(Γ₀^Ω₁, γ)`, below `kill(Γ, γ⃗)^Ω'` killed at `γ`. The live form
       of a dead borrow (`α = none`) is routed (`LftDead _ none`); that of a live borrow inside a
       folded value not hiding `α₀` is excluded by the pin pass (`hIFNH`, F-7, TC2). -/
    have hrest : α ≠ none →
        HasType D Δ ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some α₀)) ∅ w τ_p := by
      intro hα
      have hdj : Path.Disjoint π π_b := by
        rcases hcases with ⟨k, S', υ, heq, hk, -⟩ | ⟨hd, -⟩
        · exact (hdone (.inr (.inl ⟨k, S', υ, heq, hk, .inr (.inr hα)⟩))).elim
        · exact hd
      have hγ : α₀ ∈ γs := by
        rcases hnew with ⟨S, rfl⟩ | ⟨h, -, -⟩
        · exact absurd ⟨rfl, List.prefix_append _ _⟩ hdj.1
        · exact h
      have hD := hwf₁.declsWf
      have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
        ((hwf₁.bindingsWf q hq).weak hD).toBCWF
      have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
      have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun x τ hp =>
        BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ x τ hp)
      obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₁.1
      have hXb : ∀ x ∈ Ω₁.hidden, x ∉ (hideBase Γ γs).live :=
        (hcons ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).not_live
      have hh₁ : HideCtx (hideBase Γ γs) [α₀] := hh.base_hide.single hγ
      -- `α₀ ∈ γ⃗` is not yet hidden, and only reflexively constrained in the stored context
      have hdeadK : BC.LftDead ((Env.hctx (hideBase Γ γs) Ω₁).kill [α₀].toFinset) α := by
        have hunc := hh.base_hide.unc hγ
        rcases Env.hctx_lftLe_into_visible_unconstrained
            (fun hx => hXb α₀ hx (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ))))
            (fun c hc hne => (hunc c hc hne).2) hwm.1 with rfl | hd'
        · exact BC.LftDead.killSet_mem _ (by simp)
        · exact BC.LftDead.killSet_mono _ hd'
      have hcurρ : π_b.pos < Ω₁.curFrame.bindings.length := by
        unfold Env.OutsideCurFrame at hcurb₀
        omega
      /- the endable evidence below the value where the path leaves the spine of the fold,
         taken at `kill(Γ₀^Ω₁, α₀)` (TC-K): the content may mention the other lifetimes of `γ⃗` -/
      obtain ⟨Q, R, c, -, hρ, hcR, hdρ, hsrc⟩ := hr₁.1.exists_offSpine hvisπ hdj
      have hk₀ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).kill [α₀].toFinset) ∅ w
          τ_p := by
        rcases hsrc with hvisρ | ⟨rfl, hget⟩
        · have hdρ' : ∀ (e : PathElem) (S : PathElems),
              (⟨π_b.pos, Q⟩ : Path) ≠ π ++ (e :: S) :=
            fun e S he => hdρ.1 ⟨by rw [he]; rfl, by
              rw [he]
              exact List.prefix_append _ _⟩
          obtain ⟨x', root', hget', hvroot'⟩ := (hw.visiblePath_iff _ hdρ').mpr hvisρ
          change Ω'.bindings[π_b.pos]? = _ at hget'
          have hrc' : Read root' Q c := by
            cases (hw.read_disjoint hdρ).mpr hρ with
            | base hl hrd =>
                change Ω'.lookup π_b.pos = _ at hl
                rw [show Ω'.lookup π_b.pos = some root' by simp [Env.lookup, hget']] at hl
                cases hl
                exact hrd
          have hmem' : (BC.Binder.named x', root') ∈ Ω'.curFrame.bindings :=
            List.mem_of_getElem? (by
              rw [Env.curFrame_bindings_getElem?
                (by rw [hw.curFrame_bindings_length]; exact hcurρ)]
              exact hget')
          exact hinv₁.mutBorrow_killSetW_of_visible hh₁ hall₀ hρ hvisρ hcurρ
            (fun a ha hm => hviews x' root' hmem' a (Read.toBC_lifetimes_subset hrc' hvroot' ha)
              (List.mem_singleton.mp hm ▸ hγ)) hcR hdeadK
        · exact hinv₁.mutBorrow_killSetW_of_endable hh₁ hρ (.inr ⟨rfl, hget⟩) hcR hdeadK
      have hk₁ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).killOpt (some α₀)) ∅ w τ_p := by
        simpa [BC.LftCtx.killOpt] using hk₀
      exact hk₁.mono (hWK.kill (some α₀))
    refine ⟨fun hl => ?_, hrest⟩
    by_cases hα : α = none
    · subst hα
      exact (hdone (.inr (.inr (.inr (.inr (.inl (.emptyDead rfl))))))).elim
    · exact (hIFNH hα (hl.resolve_left hα)).elim
  have hdeadRoute : BC.LftDead ((hideBase Γ γs).extend Ω₁.hidden []) α →
      ((α = none ∨ Ω'.InsideFoldedNotHiding π_b α₀ →
          HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p) ∧
        (α ≠ none →
          HasType D Δ ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some α₀)) ∅ w τ_p)) := by
    intro hdeadH
    have hD := hwf₁.declsWf
    have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
      ((hwf₁.bindingsWf q hq).weak hD).toBCWF
    have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
    have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun x τ hp =>
      BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ x τ hp)
    have hh₀ : HideCtx (hideBase Γ γs) [] :=
      ⟨by simp, by simp, fun _ _ _ => by simp⟩
    have hcurρ : π_b.pos < Ω₁.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcurb₀
      omega
    have hdead₀ : BC.LftDead ((Env.hctx (hideBase Γ γs) Ω₁).kill
        ([] : List Lifetime).toFinset) α := by
      rw [List.toFinset_nil, BC.LftCtx.killSet_empty]
      exact BC.LftDead.hctx_iff.mpr hdeadH
    obtain ⟨⟨bp, bP⟩, hrb⟩ : ∃ π', π' = π_b := ⟨_, rfl⟩
    subst hrb
    have hk₀ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).kill
        ([] : List Lifetime).toFinset) ∅ w τ_p := by
      cases hr₁.1 with
      | base hl hrd =>
          obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
          change root = _ at hroot
          subst hroot
          have hρ : EnvRead Ω₁ ⟨bp, []⟩ root := .base hl (.base rfl rfl)
          cases b with
          | named x =>
              exact hinv₁.mutBorrow_killSetW_of_visible hh₀ hall₀ hρ
                ⟨x, root, hget, Value.visibleAlong_nil root⟩ hcurρ (by simp) hrd hdead₀
          | anon =>
              exact hinv₁.mutBorrow_killSetW_of_endable hh₀ hρ (.inr ⟨rfl, hget⟩) hrd hdead₀
    rw [List.toFinset_nil, BC.LftCtx.killSet_empty] at hk₀
    exact ⟨fun _ => hk₀.mono hWK, fun _ => BC.Subtype.kill_mono (some α₀) (hk₀.mono hWK)⟩
  have hinside : ∀ (k : Nat) (S : PathElems) (υ : Value), π_b = π ++ (.field k :: S) →
      υs[k]? = some υ → (υ.VisibleAlong S ∨ α₀ ∉ γs ∨ α ≠ none) →
      ((α = none ∨ Ω'.InsideFoldedNotHiding π_b α₀ →
          HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p) ∧
        (α ≠ none →
          HasType D Δ ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some α₀)) ∅ w τ_p)) := by
    intro k S υ hπb hk hSv
    subst hπb
    have hcurb : ¬ Ω₁.OutsideCurFrame (π ++ (.field k :: S)) := hcurπ
    have hc : ∀ e, (Value.adt T n true none τs υs [] none false).childAt e =
        (Value.adt T n false (some (αs', θ'₀)) τs' υs γs none false).childAt e := by
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
    have hvis₁ : υ.VisibleAlong S → Ω₁.VisiblePath (π ++ (.field k :: S)) := fun hSv =>
      (hrπ.visiblePath_append (.field k :: S)).mpr ⟨hvisπ, by
        simp only [Value.VisibleAlong]
        exact ⟨υ, hk, hSv⟩⟩
    by_cases hγ : α₀ ∈ γs
    · exfalso
      cases α with
      | none =>
          have hSv : υ.VisibleAlong S := by
            rcases hSv with h | h | h
            · exact h
            · exact absurd hγ h
            · exact absurd rfl h
          exact hdvp _ ℓ α₀ τ_p_0 τ_p w hr₁.1 (hvis₁ hSv) hcurb hγ
      | some a =>
          exact hfold (Env.InsideFoldedHiding.chain ⟨π, .field k, S, T, n, some (αs', θ'₀), τs',
              υs, γs, none, false, rfl, rfl, hw.read_written, hγ⟩)
    have hh₁ : α₀ ∈ Ω₁.hidden := hαcase.resolve_left hγ
    by_cases hP : α₀ ∈ Env.prot (hideBase Γ γs) Ω₁
    · /- protected before: still protected after (against `hnP`), or through a lifetime of `γ⃗`
         now hidden by the new folded value, a chain member of `α₀`: a live borrow is then
         chain-exempt, a dead one takes the endable route -/
      rcases fold_prot_or_chain hh hrπ hw hmemH
          (by simp [Value.anchorList, Value.folds, foldAnchors]) hP with hp' | ⟨γ, hγs, hγc⟩
      · exact absurd hp' (hnP ((hmemH α₀).mpr (.inl hh₁)))
      · cases α with
        | none => exact hdeadRoute (.emptyDead rfl)
        | some a =>
            exact absurd ⟨π, .field k, S, T, n, some (αs', θ'₀), τs', υs, γs, none, false,
                rfl, rfl, hw.read_written, .inr ⟨γ, hγs, hγc⟩⟩ hfold
    have hSv' : ¬ υ.VisibleAlong S := by
      intro hSv'
      obtain ⟨x, root, hget, hvroot⟩ := hvis₁ hSv'
      change Ω₁.bindings[π.pos]? = _ at hget
      have hl : Ω₁.lookup π.pos = some root := by simp [Env.lookup, hget]
      have hrd : Read root (π.projs ++ .field k :: S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        cases hr₁.1 with
        | base hl' hrd =>
            change Ω₁.lookup π.pos = _ at hl'
            rw [hl] at hl'
            cases hl'
            exact hrd
      have hpin : Ω₁.HiddenPinned (hideBase Γ γs) := hcons ▸ hinv₁.hiddenPinned
      exact hP (hpin x root (List.mem_of_getElem? hget)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh₁, Read.mutBorrow_initLft hrd hvroot⟩))
    -- transported from `Ω₁`
    have hf₁ : Env.FrozenKillStepsV1 D Δ (hideBase Γ γs) Ω₁ := hinv₁.frozenKillSteps.1
    have hnv₁ : ¬ Ω₁.VisiblePath (π ++ (.field k :: S)) := fun hv => hSv' (by
      have h := ((hrπ.visiblePath_append (.field k :: S)).mp hv).2
      simp only [Value.VisibleAlong] at h
      obtain ⟨υ', hk', h⟩ := h
      rw [hk] at hk'
      cases hk'
      exact h)
    have hT : ∀ β, Ω₁.InsideFoldedHiding (π ++ (.field k :: S)) β →
        Ω'.InsideFoldedHiding (π ++ (.field k :: S)) β := by
      intro β hi
      obtain ⟨π_f, e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hpos, hprojs, hrf, hmem⟩ := hi
      rcases Path.split_below_field (π := π) (k := k) (S := S) hpos hprojs with ⟨rfl, -, -⟩ | ⟨a, rfl, -⟩ | ⟨c, R, hπ⟩
      · cases EnvRead.det hrf hrπ
      · exact ⟨π ++ (.field k :: a), e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, rfl, hprojs,
          (EnvWrite.read_below_iff hrπ hw hc (by simp)).mp hrf, hmem⟩
      · have hvisπ' := hvisπ
        rw [hπ] at hvisπ'
        exact (hrf.not_folded_above_visible hvisπ').elim
    have hfold₁ : ¬ Ω₁.InsideFoldedHidingChain (π ++ (.field k :: S)) α₀ :=
      fun hi => hfold (Env.InsideFoldedHidingChain.transport
        (Env.chain_mono (fun x hx => (hmemH x).mpr (.inl hx))
          (hw.anchors_sub hrπ (List.Subperm.refl _)) α₀) hT hi)
    obtain ⟨hn, hs⟩ := hf₁ _ ℓ α₀ α τ_p_0 τ_p w
      ⟨hr₁.1, hnv₁, .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh₁, hP⟩), hfold₁⟩
    refine ⟨fun h => (hn (h.imp_right fun hin => ?_)).mono hWK, fun h => (hs h).mono (hWK.kill _)⟩
    obtain ⟨π_f, k', S'', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, υ', hpos, hprojs, hvf, hrf, hnot,
      hk', hS''⟩ := hin
    rcases Path.split_below_field (π := π) (k := k) (S := S) hpos hprojs with ⟨rfl, he, hS⟩ | ⟨a, rfl, -⟩ | ⟨c, R, hπ⟩
    · exfalso
      cases EnvRead.det hrf hw.read_written
      cases he
      subst hS
      rw [hk] at hk'
      cases hk'
      exact hSv' hS''
    · refine ⟨π ++ (.field k :: a), k', S'', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, υ', rfl,
        hprojs, ?_, (EnvWrite.read_below_iff hrπ hw hc (by simp)).mpr hrf, hnot, hk', hS''⟩
      obtain ⟨hvπ, hvS⟩ := (hw.visiblePathUpToFolded_append (.field k :: a)).mp hvf
      exact (hrπ.visiblePathUpToFolded_append (.field k :: a)).mpr
        ⟨hvπ, by simpa [Value.VisibleAlongUpToFolded] using hvS⟩
    · exfalso
      have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
      rw [hπ] at hvis'
      exact hrf.not_folded_above_visible hvis'
  rcases hdone with hroute | ⟨k, S, υ, hπb, hk, hSv⟩ | hvar | ⟨hdead, havoid⟩ | hdeadH |
    ⟨hdj, havoid⟩
  · /- below a bottom, in a forgettable content, or in an anonymous binding: the kill-step of
       Forgettable-MutableBorrow -/
    have hk := hroute.mutBorrow_kill hwf₁.toWellFormed hanon₁ hr₁.1
    obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₁.1
    have hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω₁) α (some α₀) := hwm.1
    refine ⟨fun h => ?_, fun _ => (hk.mono (BC.Ctx.Le.kill_le hle)).mono (hWK.kill _)⟩
    rcases h with rfl | hin
    · exact hk.mono hWK
    · exact absurd (hr₁.2 hin.visiblePathUpToFolded) hroute.not_visiblePathUpToFolded
  · /- inside the new folded value: a live borrow with `α₀ ∈ γ⃗` is exempt, a dead visible
       one was pinned; with `α₀ ∉ γ⃗` the initial lifetime was hidden before the fold, so the
       borrow was subject in `Ω₁` (at a visible position it would be a hidden initial lifetime of
       a named binding) -/
    exact hinside k S υ hπb hk hSv
  · /- below a type variable: the value there is frozen, but neither a lifetime to hide nor a
       hidden one is frozen -/
    exfalso
    have hfr : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).Frozen (hideBase Γ γs) :=
      (show Env.VarPayloadsFrozen _ Ω₁ by simpa [Env.consAnonList] using
        hinv₁.varFrozen).envRead_frozen_of_underVar hr₁.1 hvar
    have hα₀ : α₀ ∈ (hideBase Γ γs).frozen := hfr.1
    rcases hαcase with hγ | hh₁
    · have hm : α₀ ∈ γs.toFinset ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hh.base_frozen ▸ hα₀⟩
      rw [hh.notFrozen] at hm
      simp at hm
    · have hm : α₀ ∈ Ω₁.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh₁, BC.LftCtx.live_sub_lifetimes _ α₀
          ((hideBase Γ γs).frozenLive hα₀)⟩
      rw [(hcons ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).2.1] at hm
      simp at hm

  · /- a borrow dead in `Γ₀`: dead in `Γ₀^Ω₁` too (the endable route), or its current lifetime
       is hidden; then `α₀` is hidden (`Env.hctx_lftLe_hidden`), not in `γ⃗`, and the borrow lies
       inside the new folded value -/
    by_cases hdH : BC.LftDead ((hideBase Γ γs).extend Ω₁.hidden []) α
    · exact hdeadRoute hdH
    obtain ⟨a, rfl⟩ : ∃ a, α = some a := by
      cases α with
      | none => exact absurd (.emptyDead rfl) hdH
      | some a => exact ⟨a, rfl⟩
    have haH : a ∈ Ω₁.hidden := by
      by_contra hna
      apply hdH
      refine .dead rfl fun hl => ?_
      rcases (BC.LftCtx.extend_nil_live _ _ a).mp hl with h | h
      · cases hdead with
        | dead hdeq hn => cases hdeq; exact hn h
        | emptyDead hdeq => cases hdeq
      · exact hna h
    obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₁.1
    have hXb : ∀ x ∈ Ω₁.hidden, x ∉ (hideBase Γ γs).live :=
      (hcons ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).not_live
    obtain ⟨y, hy, hyH⟩ := Env.hctx_lftLe_hidden hXb hwm.1 a rfl haH
    cases hy
    have hα₀γ : α₀ ∉ γs := fun hγ =>
      hXb α₀ hyH (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ)))
    rcases hcases with ⟨k, S, υ, hπb, hk, -⟩ | ⟨hdj, -⟩
    · exact hinside k S υ hπb hk (.inr (.inl hα₀γ))
    · exfalso
      rcases hnew with ⟨S, rfl⟩ | ⟨h, -, -⟩
      · exact absurd ⟨rfl, List.prefix_append _ _⟩ hdj.1
      · exact hα₀γ h

  · exact hdeadRoute hdeadH

  · /- a borrow disjoint from the new folded value, whose content and promise mention none of
       `γ⃗`: its current lifetime dies with `γ⃗`, and the endable evidence below the value where
       its path leaves the spine of the fold (whose BC view avoids `γ⃗`), taken in
       `Γ₀ ∪ {hidden(Ω₁), ∅}` (Q5), types its content in `kill(Γ, γ⃗) ∪ {hidden(Ω₁), ∅}` -/
    have hγ : α₀ ∈ γs := by
      rcases hnew with ⟨S, rfl⟩ | ⟨h, -, -⟩
      · exact absurd ⟨rfl, List.prefix_append _ _⟩ hdj.1
      · exact h
    have hD := hwf₁.declsWf
    have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
      ((hwf₁.bindingsWf q hq).weak hD).toBCWF
    have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
    have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun x τ hp =>
      BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ x τ hp)
    obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₁.1
    have hXb : ∀ x ∈ Ω₁.hidden, x ∉ (hideBase Γ γs).live :=
      (hcons ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).not_live
    have hγX : ∀ a ∈ γs.toFinset, a ∉ Ω₁.hidden := fun a ha hx =>
      hXb a hx (hh.base_live.mpr (hh.live ha))
    have hgroupB : BC.NoOutliveFrozen (hideBase Γ γs) γs.toFinset := fun a ha =>
      hh.base_hide.mem_kill_live.mpr ⟨(hideBase Γ γs).frozenLive ha, fun hg => by
        have hm : a ∈ γs.toFinset ∩ (hideBase Γ γs).frozen :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hg, ha⟩
        rw [hh.base_hide.notFrozen] at hm
        simp at hm⟩
    have hK : (Env.hctx (hideBase Γ γs) Ω₁).kill γs.toFinset =
        Env.hctx (Γ.kill γs.toFinset) Ω₁ := by
      rw [← hh.base_kill, ← Env.hctx_killSet_filter hXb hgroupB, Finset.filter_true_of_mem hγX]
    -- `α₀ ∈ γ⃗` is not yet hidden, and only reflexively constrained in the stored context
    have hdeadKH : BC.LftDead ((Env.hctx (hideBase Γ γs) Ω₁).kill γs.toFinset) α := by
      have hunc := hh.base_hide.unc hγ
      rcases Env.hctx_lftLe_into_visible_unconstrained (hγX α₀ (List.mem_toFinset.mpr hγ))
          (fun c hc hne => (hunc c hc hne).2) hwm.1 with rfl | hd'
      · exact BC.LftDead.killSet_mem _ (List.mem_toFinset.mpr hγ)
      · exact BC.LftDead.killSet_mono _ hd'
    have hcurρ : π_b.pos < Ω₁.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcurb₀
      omega
    obtain ⟨Q, R, c, -, hρ, hcR, hdρ, hsrc⟩ := hr₁.1.exists_offSpine hvisπ hdj
    have hk₀ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).kill γs.toFinset) ∅ w
        τ_p := by
      rcases hsrc with hvisρ | ⟨rfl, hget⟩
      · have hdρ' : ∀ (e : PathElem) (S : PathElems), (⟨π_b.pos, Q⟩ : Path) ≠ π ++ (e :: S) :=
          fun e S he => hdρ.1 ⟨by rw [he]; rfl, by
            rw [he]
            exact List.prefix_append _ _⟩
        obtain ⟨x', root', hget', hvroot'⟩ := (hw.visiblePath_iff _ hdρ').mpr hvisρ
        change Ω'.bindings[π_b.pos]? = _ at hget'
        have hrc' : Read root' Q c := by
          cases (hw.read_disjoint hdρ).mpr hρ with
          | base hl hrd =>
              change Ω'.lookup π_b.pos = _ at hl
              rw [show Ω'.lookup π_b.pos = some root' by simp [Env.lookup, hget']] at hl
              cases hl
              exact hrd
        have hmem' : (BC.Binder.named x', root') ∈ Ω'.curFrame.bindings :=
          List.mem_of_getElem? (by
            rw [Env.curFrame_bindings_getElem? (by rw [hw.curFrame_bindings_length]; exact hcurρ)]
            exact hget')
        exact hinv₁.mutBorrow_killSetW_of_visible hh.base_hide hall₀ hρ hvisρ hcurρ
          (fun a ha => hviews x' root' hmem' a (Read.toBC_lifetimes_subset hrc' hvroot' ha)) hcR
          hdeadKH
      · exact hinv₁.mutBorrow_killSetW_of_endable hh.base_hide hρ (.inr ⟨rfl, hget⟩) hcR
          hdeadKH
    rw [hK] at hk₀
    have hbcw := (hwm.weak hD).toBCWF
    simp only [Value.toBC, BC.Ty.WellFormed.mutBorrow_iff] at hbcw
    obtain ⟨-, hτw, hww, -⟩ := hbcw
    have hk' : HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p :=
      BC.Subtype.hctx_of_hidden_add hD hmemH
        (fun p hp => hw.anchors_sub hrπ (List.Subperm.refl _) _ hp)
        (fun x hx => (havoid x hx).1) (fun x hx => (havoid x hx).2) hww.toL hww.closed
        hτw.closed hk₀
    exact ⟨fun _ => hk', fun _ => BC.Subtype.kill_mono (some α₀) hk'⟩

/-- **A lifetime above one rooted at `Z` is rooted at `Z`** in `Γ^Ω` (a copy of
    `Env.lftLe_hctx_rooted`, `Call/Frame/InitProtCallPtr.lean`, which is not imported here): a step
    along a stored constraint stays in `Z`, a step along an anchor pair reaches a hidden lifetime
    from `Z`, and no lifetime rooted at `Z` is dead in `Γ^Ω`. -/
theorem Env.lftLe_hctx_rooted_fh {Γ : BC.LftCtx} {Ω : Env} {Z : Finset Lifetime}
    (hZ : Z ⊆ Γ.live) (hcl : ∀ c ∈ Γ.constraints, c.shorter ∈ Z → c.longer ∈ Z)
    (hX : ∀ a ∈ Ω.hidden, a ∉ Γ.live) {a b : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) a b) :
    ∀ x, a = some x → x ∈ Z ∪ Ω.reach Z → ∃ y, b = some y ∧ y ∈ Z ∪ Ω.reach Z := by
  induction h with
  | refl he =>
      intro x hx hm
      exact ⟨x, he ▸ hx, hm⟩
  | @assum α β hc =>
      intro x hx hm
      cases hx
      refine ⟨β, rfl, ?_⟩
      rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hm with hz | hr
        · exact Finset.mem_union_left _ (hcl _ hc hz)
        · exact absurd (Γ.liveValid _ hc).1
            (hX α (List.mem_toFinset.mp (Env.reach_subset_hidden Ω Z hr)))
      · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map,
          List.mem_filter, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨ζ, η⟩, ⟨hp, hη⟩, he⟩, -⟩ := hc
        simp only [BC.LftConstraint.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine Finset.mem_union_right _ (Env.mem_reach.mpr ?_)
        rcases Finset.mem_union.mp hm with hz | hr
        · exact ⟨ζ, hz, .single ⟨hp, hη⟩⟩
        · obtain ⟨ζ₀, hζ₀, hr₀⟩ := Env.mem_reach.mp hr
          exact ⟨ζ₀, hζ₀, .tail hr₀ ⟨hp, hη⟩⟩
  | trans _ _ ih₁ ih₂ =>
      intro x hx hm
      obtain ⟨y, hy, hym⟩ := ih₁ x hx hm
      exact ih₂ y hy hym
  | deadLe hd =>
      intro x hx hm
      subst hx
      cases hd with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn =>
          cases hα_eq
          exfalso
          apply hn
          rcases Finset.mem_union.mp hm with hz | hr
          · exact Finset.mem_union_left _ (hZ hz)
          · exact Finset.mem_union_right _ (Env.reach_subset_hidden Ω Z hr)

/-- **The chain lemma** (`reports/bc3-inv-form.md` §1.1, round 28). In a hide context, let `α₀` be
    hidden in `Ω` and unprotected after the hide (`α₀ ∉ prot(kill(Γ, γ⃗), Ω')`, where `Ω'` keeps the
    anchors of `Ω`). A lifetime `r`, live in `Γ₀ = hideBase Γ γ⃗` (so not hidden), with
    `r ≤ α₀` in `Γ₀^Ω`, is a lifetime of `γ⃗`: otherwise `r` is live in `kill(Γ, γ⃗)`, whose live
    lifetimes are closed under the constraints of `Γ₀` (`HideCtx.unconstrained`), so `α₀` is rooted
    there (`Env.lftLe_hctx_rooted_fh`): live in `Γ₀` (but hidden), or reached from
    `kill(Γ, γ⃗).live` through the anchors, i.e. protected after the hide. -/
theorem Env.le_unprotAfterHide_mem {Γ : BC.LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs)
    {Ω Ω' : Env} (hX : ∀ z ∈ Ω.hidden, z ∉ (hideBase Γ γs).live)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) {α₀ r : Lifetime} (hα₀ : α₀ ∈ Ω.hidden)
    (hnP : α₀ ∉ Env.prot (Γ.kill γs.toFinset) Ω') (hr : r ∈ (hideBase Γ γs).live)
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some r) (some α₀)) : r ∈ γs := by
  by_contra hrγ
  have hZ : (Γ.kill γs.toFinset).live ⊆ (hideBase Γ γs).live := fun z hz =>
    hh.base_live.mpr (hh.mem_kill_live.mp hz).1
  have hcl : ∀ c ∈ (hideBase Γ γs).constraints, c.shorter ∈ (Γ.kill γs.toFinset).live →
      c.longer ∈ (Γ.kill γs.toFinset).live := fun c hc _ => by
    obtain ⟨hc', -, hl⟩ := hh.mem_base_constraints.mp hc
    exact hh.mem_kill_live.mpr ⟨(Γ.liveValid c hc').2, hl⟩
  have hrZ : r ∈ (Γ.kill γs.toFinset).live := hh.mem_kill_live.mpr ⟨hh.base_live.mp hr, hrγ⟩
  obtain ⟨y, hy, hym⟩ := Env.lftLe_hctx_rooted_fh hZ hcl hX hle r rfl (Finset.mem_union_left _ hrZ)
  cases hy
  rcases Finset.mem_union.mp hym with hz | hrch
  · exact hX α₀ hα₀ (hZ hz)
  · exact hnP (Env.reach_mono_of_anchors subset_rfl hanc hrch)

/-- **(c) `frozen_kill_steps` after the fold**, in `kill(Γ, γ⃗)`, for an environment where the
    pins of policy P have been applied. Borrows strictly above the fold path are visible; those
    disjoint from it that were subject in `Ω₁` are transported (the context is unchanged,
    `HideCtx.kill_extend`); the others are newly subject (`fold_hide_frozenKillSteps_new`). -/
theorem fold_hide_frozenKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₁ : Env}
    {σ : SymbolicId → SymbolicId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Env.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbolicIds σ))
    (hdvp : Env.DeadVisiblePinned γs Ω₁)
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {αs' : List (Option Lifetime)} {θ'₀ : BC.Ty} {υs : List Value} {Ω' : Env}
    (hrπ : EnvRead Ω₁ π (.adt T n true none τs υs [] none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some (αs', θ'₀)) τs' υs γs none false) Ω')
    (hcurπ : ¬ Ω₁.OutsideCurFrame π)
    (hviews : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∉ γs)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) (hvisπ : Ω₁.VisiblePath π)
    (hpass : Env.FoldPinnedOutside (Γ.kill γs.toFinset) Ω' π)
    (hcons' : ∀ b v, (b, v) ∈ Ω'.bindings → v.ConsHidesNothing) :
    Env.FrozenKillStepsV1 D Δ (Γ.kill γs.toFinset) Ω' := by
  have hextK : (Γ.kill γs.toFinset).extend Ω'.hidden [] =
      (hideBase Γ γs).extend Ω₁.hidden [] := hh.kill_extend hmemH
  have hf : Env.FrozenKillStepsV1 D Δ (hideBase Γ γs) Ω₁ := hinv₁.frozenKillSteps.1
  have hfrz : (Γ.kill γs.toFinset).frozen = (hideBase Γ γs).frozen := by
    rw [hh.kill_frozen, hh.base_frozen]
  have hlen := hw.curFrame_bindings_length
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcondL, hfold⟩
  have hnP : α₀ ∈ Ω'.hidden → α₀ ∉ Env.prot (Γ.kill γs.toFinset) Ω' := fun hh' hp =>
    hcondL.elim (fun h => (Finset.mem_sdiff.mp h).2 hp)
      (fun h => h.2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hh')))
  have hcond : α₀ ∈ Ω'.hidden ∨
      (Ω'.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.kill γs.toFinset).frozen) :=
    hcondL.imp (fun h => List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)
      fun ⟨ho, hn⟩ => ⟨ho, fun h => hn (Finset.mem_union_left _ h)⟩
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, -, -, -, -⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    have hout : Ω'.OutsideCurFrame π_b ↔ Ω₁.OutsideCurFrame π_b := by
      unfold Env.OutsideCurFrame
      rw [hlen]
    by_cases hsub : α₀ ∈ Ω₁.hidden ∨ (Ω₁.OutsideCurFrame π_b ∧ α₀ ∉ (hideBase Γ γs).frozen)
    · by_cases hP : α₀ ∈ Env.prot (hideBase Γ γs) Ω₁
      · /- protected before: still protected after (against `hnP`), or it loses its protection
           through a lifetime of `γ⃗` now hidden by the new folded value -/
        rcases fold_prot_or_chain hh hrπ hw hmemH
            (by simp [Value.anchorList, Value.folds, foldAnchors]) hP with hp' | hγc
        · exact absurd hp'
            (hnP ((hmemH α₀).mpr (.inl (List.mem_toFinset.mp (Env.prot_subset_hidden _ _ hP)))))
        · /- the live form inside a folded value not hiding `α₀`: pinnable (F-7), so the pin pass
             left no live borrow there off the new folded value -/
          have hIFNH : α ≠ none → Ω'.InsideFoldedNotHiding π_b α₀ → False := by
            intro hα hin
            have hh' : α₀ ∈ Ω'.hidden :=
              (hmemH α₀).mpr (.inl (List.mem_toFinset.mp (Env.prot_subset_hidden _ _ hP)))
            obtain ⟨S, hS⟩ := hpass π_b ℓ α₀ α τ_p_0 τ_p w hr
              (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh', hnP hh'⟩) hnv
              (hin.pinnable_of_not_exempt hcons' hfold)
            exact hd.1 ⟨by rw [hS]; rfl, by rw [hS]; exact List.prefix_append _ _⟩
          have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
          have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
            hcons₁ ▸ hinv₁.core.wellFormedAndLive
          have hanon₁ : Env.AnonDroppable D Δ (Env.hctx (hideBase Γ γs) Ω₁) Ω₁ :=
            hcons₁ ▸ hinv₁.core.anonDroppable
          have hWK₀ : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω₁)
              (Env.hctx (Γ.kill γs.toFinset) Ω') :=
            Env.hctx_le (by rw [hextK]; exact BC.Ctx.Le.refl _) fun _ _ h _ =>
              .inl (hw.anchors_sub hrπ (List.Subperm.refl _) _ h)
          have hh₁ : α₀ ∈ Ω₁.hidden := List.mem_toFinset.mp (Env.prot_subset_hidden _ _ hP)
          /- a borrow of the current frame whose current lifetime is dead in `Γ₀ ∪ {hidden(Ω₁), ∅}`:
             the endable evidence taken there (Q5) -/
          have hdeadCur : BC.LftDead ((hideBase Γ γs).extend Ω₁.hidden []) α →
              ¬ Ω₁.OutsideCurFrame π_b →
              HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p := by
            intro hdeadH hcurb₀
            have hD := hwf₁.declsWf
            have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
              ((hwf₁.bindingsWf q hq).weak hD).toBCWF
            have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
            have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun x τ hq =>
              BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ x τ hq)
            have hh₀ : HideCtx (hideBase Γ γs) [] :=
              ⟨by simp, by simp, fun _ _ _ => by simp⟩
            have hcurρ : π_b.pos < Ω₁.curFrame.bindings.length := by
              unfold Env.OutsideCurFrame at hcurb₀
              omega
            have hdead₀ : BC.LftDead ((Env.hctx (hideBase Γ γs) Ω₁).kill
                ([] : List Lifetime).toFinset) α := by
              rw [List.toFinset_nil, BC.LftCtx.killSet_empty]
              exact BC.LftDead.hctx_iff.mpr hdeadH
            obtain ⟨⟨bp, bP⟩, hrb⟩ : ∃ π', π' = π_b := ⟨_, rfl⟩
            subst hrb
            have hk₀ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).kill
                ([] : List Lifetime).toFinset) ∅ w τ_p := by
              cases hr₀ with
              | base hl hrd =>
                  obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
                  change root = _ at hroot
                  subst hroot
                  have hρ : EnvRead Ω₁ ⟨bp, []⟩ root := .base hl (.base rfl rfl)
                  cases b with
                  | named x =>
                      exact hinv₁.mutBorrow_killSetW_of_visible hh₀ hall₀ hρ
                        ⟨x, root, hget, Value.visibleAlong_nil root⟩ hcurρ (by simp) hrd hdead₀
                  | anon =>
                      exact hinv₁.mutBorrow_killSetW_of_endable hh₀ hρ (.inr ⟨rfl, hget⟩) hrd
                        hdead₀
            rw [List.toFinset_nil, BC.LftCtx.killSet_empty] at hk₀
            exact hk₀.mono hWK₀
          have hrest : (α = none → Ω₁.OutsideCurFrame π_b →
                HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p) ∧
              (α ≠ none →
                HasType D Δ ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some α₀)) ∅ w τ_p) := by
            by_cases hdone : Ω₁.ForgetRoute π_b ∨ PathElem.var ∈ π_b.projs ∨
                (BC.LftDead ((hideBase Γ γs).extend Ω₁.hidden []) α ∧ ¬ Ω₁.OutsideCurFrame π_b)
            · rcases hdone with hroute | hvar | ⟨hdeadH, hcurb₀⟩
              · /- below a bottom, in a forgettable content, or in an anonymous binding: the
                   kill-step of Forgettable-MutableBorrow -/
                have hk := hroute.mutBorrow_kill hwf₁.toWellFormed hanon₁ hr₀
                obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₀
                refine ⟨fun hα _ => ?_,
                  fun _ => (hk.mono (BC.Ctx.Le.kill_le hwm.1)).mono (hWK₀.kill _)⟩
                subst hα
                exact hk.mono hWK₀
              · -- below a type variable: the value there is frozen, a hidden lifetime is not
                exfalso
                have hfr : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).Frozen (hideBase Γ γs) :=
                  (show Env.VarPayloadsFrozen _ Ω₁ by simpa [Env.consAnonList] using
                    hinv₁.varFrozen).envRead_frozen_of_underVar hr₀ hvar
                have hm : α₀ ∈ Ω₁.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
                  Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh₁,
                    BC.LftCtx.live_sub_lifetimes _ α₀ ((hideBase Γ γs).frozenLive hfr.1)⟩
                rw [(hcons₁ ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).2.1] at hm
                simp at hm
              · exact ⟨fun _ ho => absurd ho hcurb₀,
                  fun _ => BC.Subtype.kill_mono (some α₀) (hdeadCur hdeadH hcurb₀)⟩
            /- #8 (R27.13 §3; R27.26 route (F)). A dead borrow outside the current frame:
               `dead_forms_outer` gives its form, or puts `α₀` in `Γ₀.frozen ∪ frz(Γ₀, Ω₁)`, which
               stays protected after the hide, against `hnP`. A live borrow with a good header: the derived kill-step
               (`Env.headerForm_initDead`); with a bad header (inside or outside the current frame):
               `hres` (proved since round m220B). -/
            obtain ⟨⟨bp, bP⟩, hrb⟩ : ∃ π', π' = π_b := ⟨_, rfl⟩
            subst hrb
            obtain ⟨b, root, hget, hrr⟩ : ∃ b root, Ω₁.bindings[bp]? = some (b, root) ∧
                Read root bP (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
              cases hr₀ with
              | base hl hrd =>
                  obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
                  change root = _ at hroot
                  subst hroot
                  exact ⟨b, _, hget, hrd⟩
            have hh₁' : α₀ ∈ Ω'.hidden := (hmemH α₀).mpr (.inl hh₁)
            have hlost : α₀ ∉ (hideBase Γ γs).frozen ∪ Env.frz (hideBase Γ γs) Ω₁ := by
              intro hfz
              rcases Finset.mem_union.mp hfz with hf | hf
              · have hm : α₀ ∈ Ω₁.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
                  Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh₁,
                    BC.LftCtx.live_sub_lifetimes _ α₀ ((hideBase Γ γs).frozenLive hf)⟩
                rw [(hcons₁ ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).2.1] at hm
                simp at hm
              · exact hnP hh₁' (Env.reach_mono_of_anchors
                  (fun a ha => hh.mem_kill_live_of_frozen (hh.base_frozen ▸ ha))
                  (fun p hp => hw.anchors_sub hrπ (List.Subperm.refl _) _ hp) hf)
            have hnifhc : ¬ Ω₁.InsideFoldedHidingChain ⟨bp, bP⟩ α₀ := fun hi =>
              hfold (Env.InsideFoldedHidingChain.transport
                (Env.chain_mono (fun x hx => (hmemH x).mpr (.inl hx))
                  (hw.anchors_sub hrπ (List.Subperm.refl _)) α₀)
                (fun β hiβ => hiβ.write_disjoint hw hvisπ hd) hi)
            /- #8 residue (R27.13 §3 #8, `bc3-hcs-design-v17.md` §3.1 G-5; B12, live part only since
               round 13: the dead outer half is `hdeadOut`, from the derived `dead_forms_outer`).
               (i) a borrow in an anonymous binding: closed by APS
               (`Env.CoreSimInvariant.anonDroppable_forms`). (ii) a named borrow at a position
               pinnable in `Ω'`: excluded by the pass (`hpass` puts it below the fold path, which
               `hd` excludes). (iii) below a forgettability blocker (`⊥(some v)`, CRL, VML,
               `RL(false)`), position (B): closed by `Env.blockerForgettable_killStep` (R27.33 §2).
               B12 (iii), position (A) (closed in round m220B): a live named borrow, with no good header, not
               pinnable in `Ω'`, not on a forget route and below no forgettability blocker, i.e.
               below the content of a PMB / CMB (a folded blocker hides `α₀`'s chain: excluded in
               `Ω₁` by not-IFHC, and the new fold is off `M`'s path). Wired in round 19: w1's
               `DeadFormsImage.form_of_pmb_mirror_live` / `form_of_cmb_mirror_live`
               (`Sim/Environment/LiveMirror.lean`), now through the live composed chain
               `form_live_fromVisible` (`FoldBlockerForms.lean`, round 34; round m220B: through folds
               with existentials, `FoldExLink.form_live_fromVisible_link`), give the kill-step at `α₀`
               from the content's WF tie at a BC-visible PMB/CMB of a current-frame binding; the outer
               frame by `outer_prot_forms`. (A fold on the path hiding `α₀`'s chain is excluded by
               `hnifhc`; a live image region is
               excluded by the Fold context, `Env.le_unprotAfterHide_mem` and `hviews`; R-IMG-HDR,
               Subtype-Cons-Adt included, by `form_of_mirror_live_peel`.) (The earlier
               `Env.pmbContent_liveImage_live` route is FALSE as a WF-level claim.) The premise
               `hbad` (no good header) is the case condition of the residue (round 14). -/
            have hres : (∀ β P C, Ω₁.BCHeaderAt D ⟨bp, bP⟩ β P C →
                  ¬ BC.Subtype D Δ.toBC (Env.hctx (hideBase Γ γs) Ω₁) ∅ C P) → α ≠ none →
                HasType D Δ ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some α₀)) ∅ w τ_p := by
              cases b with
              | anon =>
                  have hvar : ∀ e ∈ bP, e ≠ .var := fun e he hev =>
                    hdone (.inr (.inl (hev ▸ he)))
                  have hk := hinv₁.core.anonDroppable_forms (List.mem_of_getElem? hget) hvar hrr
                  rw [hcons₁] at hk
                  obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₀
                  exact fun _ _ => (hk.mono (BC.Ctx.Le.kill_le hwm.1)).mono (hWK₀.kill _)
              | named x =>
                  intro hbad
                  /- position (B) (R27.33 §2): below a forgettability blocker, the blocker's own
                     `Forgettable` of its content gives the kill-step at the view
                     (`Env.blockerForgettable_killStep`), monotone to `α₀`. -/
                  by_cases hB : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y c : Value),
                      bP = P₁ ++ e :: P₂ ∧ Read root P₁ y ∧ y.forgetSourceAt e = some c
                  · obtain ⟨P₁, e, P₂, y, c, hbP, hy, hc⟩ := hB
                    have hvar : ∀ e' ∈ P₂, e' ≠ .var := fun e' he' hev =>
                      hdone (.inr (.inl (by
                        change PathElem.var ∈ bP
                        rw [hbP, ← hev]
                        exact List.mem_append_right _ (List.mem_cons_of_mem _ he'))))
                    rw [hbP] at hrr
                    obtain ⟨y', hy', hrest⟩ := Read.split hrr
                    obtain rfl := Read.det hy' hy
                    obtain ⟨d, hd, hrd'⟩ := Read.cons_iff.mp hrest
                    rw [Value.childAt_of_forgetSourceAt hc] at hd
                    cases hd
                    have hk := Env.blockerForgettable_killStep hwf₁.toWellFormed hget hy hc hvar hrd'
                    obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₀
                    exact fun _ => (hk.mono (BC.Ctx.Le.kill_le hwm.1)).mono (hWK₀.kill _)
                  by_cases hpin' : Ω'.PinnablePath α₀ ⟨bp, bP⟩
                  · obtain ⟨S, hS⟩ := hpass ⟨bp, bP⟩ ℓ α₀ α τ_p_0 τ_p w hr
                      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh₁', hnP hh₁'⟩) hnv hpin'
                    exact absurd ⟨by rw [hS]; rfl, by rw [hS]; exact List.prefix_append _ _⟩ hd.1
                  · /- position (A) (round 19): below a PMB/CMB content at a named current-frame
                       binding, the live composed chain (`form_live_fromVisible`, round 34; formerly
                       w1's live mirror), with the endability
                       of `Ω₁.toBC` in `hideBase Γ γ⃗` (as `hall₀`). -/
                    intro hα
                    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
                    have hD := hwf₁.declsWf
                    have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
                      ((hwf₁.bindingsWf q hq).weak hD).toBCWF
                    have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
                    have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun q hq hmq =>
                      BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ q hq hmq)
                    have hX : ∀ z ∈ Ω₁.hidden, z ∉ (hideBase Γ γs).live :=
                      (hcons₁ ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).not_live
                    have hl : Ω₁.lookup bp = some root := by simp [Env.lookup, hget]
                    have hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω₁) (some a) (some α₀) :=
                      hwf₁.toWellFormed.view_le_init (.base (π := ⟨bp, bP⟩) hl hrr)
                    have hHW : Env.HiddenWf (hideBase Γ γs) Ω₁ := hcons₁ ▸ hinv₁.hiddenWf
                    have h8 : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).killOpt (some α₀)) ∅ w τ_p ∨
                        Ω₁.OutsideCurFrame ⟨bp, bP⟩ ∨
                        (∃ Q e S y, bP = Q ++ e :: S ∧ root.VisibleAlong Q ∧ Read root Q y ∧
                          (∀ e', y.visibleChildAt e' = none) ∧
                          DeadFormsImage.LiveRegion (Env.hctx (hideBase Γ γs) Ω₁)
                            y.toBC.lifetimes a) := by
                      by_cases hcurb : Ω₁.OutsideCurFrame ⟨bp, bP⟩
                      · exact .inr (.inl hcurb)
                      by_cases hPC : ∃ P₁ e P₂ u c τ_c, bP = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
                          PinnedFormSteps.PinnedStored u c τ_c ∧
                          Read c P₂ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
                      · /- below a PMB/CMB: the live composed chain from the first invisible step
                           (round 34; round m220B: through folds with existentials,
                           `FoldExLink.form_live_fromVisible_link`, whose fold outcome is
                           `InsideFoldedHidingChain`, against `hnifhc`) -/
                        obtain ⟨P₁, e, P₂, u, c, τ_c, hbP, hu, hst, hrc⟩ := hPC
                        rcases DeadFormsImage.Read.split_firstInvisible_fbf hrr with hva |
                            ⟨Q, e₁, S, y, d, hQS, hvQ, hy, hd', hdv, hds⟩
                        · exfalso
                          rw [hbP] at hva
                          obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hu (e :: P₂)).mp hva
                          obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvo
                          rcases hst with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ |
                              ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, rfl⟩
                          · simp [Value.visibleChildAt] at hc'
                          · simp [Value.visibleChildAt] at hc'
                        · rcases FoldExLink.form_live_fromVisible_link (π := ⟨bp, bP⟩)
                              hwf₁.toWellFormed hHW hwf₁.allLive hall₀ hget hcurb hQS
                              hvQ hy hd' hds hle (hHW.2.2.1 x root (List.mem_of_getElem? hget))
                              (fun e' he' heq => hdone (.inr (.inl (heq ▸ he'))))
                              (fun P₁' e' P₂' y' d' hs hy' hsrc => hB ⟨P₁', e', P₂', y', d', hs, hy', hsrc⟩)
                            with hk | hreg | hfc
                          · exact .inl (HasType.kill_le hk hle)
                          · exact .inr (.inr ⟨Q, e₁, S, y, hQS, hvQ, hy,
                              DeadFormsImage.Value.noVisibleChild_fbf hd' hdv, hreg⟩)
                          · exact absurd hfc hnifhc
                      · /- no PMB/CMB content entered: the path is pinnable in `Ω'`, against
                           `hpin'` -/
                        exfalso
                        obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
                        obtain ⟨u₀, hu₀⟩ := hw.binder_back hb'
                        rw [hget] at hu₀
                        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hu₀)
                        have hmem' : (BC.Binder.named x, root') ∈ Ω'.bindings :=
                          List.mem_of_getElem? hb'
                        have hl' : Ω'.lookup bp = some root' := by simp [Env.lookup, hb']
                        refine hpin' ⟨x, root', hb', fun P₁ e P₂ y hsplit hy hblk => ?_⟩
                        change bP = P₁ ++ e :: P₂ at hsplit
                        rcases EnvWrite.read_cases hw (EnvRead.base (π := ⟨bp, P₁⟩) hl' hy) with
                          ⟨-, hr₁⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, old, hold, hwo⟩
                        · obtain ⟨b₁, r₁, hb₁, hy₁⟩ := EnvRead.iff_bindings.mp hr₁
                          rw [hget] at hb₁
                          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
                          have hrr' := hrr
                          rw [hsplit] at hrr'
                          obtain ⟨y', hy', hrest⟩ := Read.split hrr'
                          obtain rfl := Read.det hy' hy₁
                          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
                          rcases Value.pinBlocks_childAt hblk hc with hfs | ⟨τ_c, hst⟩ |
                              ⟨T₁, n₁, cons₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, rfl, η, hη, hHη⟩
                          · exact hB ⟨P₁, e, P₂, _, c, hsplit, hy₁, hfs⟩
                          · exact hPC ⟨P₁, e, P₂, _, c, τ_c, hsplit, hy₁, hst, hrc⟩
                          · cases cons₁ with
                            | false =>
                                refine hfold ⟨⟨bp, P₁⟩, e, P₂, T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁,
                                  rfl, hsplit, .base hl' hy, ?_⟩
                                rcases hHη with rfl | hch
                                · exact .inl hη
                                · exact .inr ⟨η, hη, hch⟩
                            | true =>
                                have hnil := hcons' _ _ hmem' P₁ T₁ n₁ hdr₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ hy
                                subst hnil
                                simp at hη
                        · have hpos : bp = π.pos := congrArg Path.pos hS
                          have hS' : P₁ = π.projs ++ S := congrArg Path.projs hS
                          refine hd.1 ⟨hpos.symm, ?_⟩
                          change π.projs <+: bP
                          rw [hsplit, hS', List.append_assoc]
                          exact List.prefix_append _ _
                        · have hpos : π.pos = bp := congrArg Path.pos hS
                          have hprj : π.projs = P₁ ++ S := congrArg Path.projs hS
                          obtain ⟨xv, vv, hbv, hvv⟩ := hvisπ
                          rw [hpos, hget] at hbv
                          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hbv)
                          obtain ⟨b₁, r₁, hb₁, hold'⟩ := EnvRead.iff_bindings.mp hold
                          rw [hget] at hb₁
                          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
                          obtain ⟨s₀, S₀, rfl⟩ := List.exists_cons_of_ne_nil hSne
                          rw [hprj] at hvv
                          obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hold' (s₀ :: S₀)).mp hvv
                          obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvo
                          have hblk' : old.PinBlocks _ := ((Write.head_cons hwo).1 _).mp hblk
                          obtain ⟨T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, rfl, η, hη, -⟩ :=
                            Value.pinBlocks_visibleChildAt hblk' hc'
                          have hnil := ((hwf₁.bindingsWf _ (List.mem_of_getElem? hget)).consHidesNothing
                            hD) P₁ T₁ n₁ hdr₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ hold'
                          subst hnil
                          simp at hη
                    rcases h8 with hk | hR8
                    · exact hk.mono (hWK₀.kill _)
                    · /- Round 28: a live region of the stored type below `a` is excluded. A live
                         non-hidden `r ≤ a ≤ α₀` lies in `γ⃗` (`Env.le_unprotAfterHide_mem`: `α₀` is
                         unprotected after the hide), but `r` is a lifetime of the BC view of the
                         named current-frame binding, unchanged by the Fold (the PMB/CMB is off
                         the fold path), which `hviews` keeps free of `γ⃗`. -/
                      have hnoLive : ∀ P₁ e P₂ u, bP = P₁ ++ e :: P₂ → Read root P₁ u →
                          root.VisibleAlong P₁ → (∀ e', u.visibleChildAt e' = none) →
                          ¬ Ω₁.OutsideCurFrame ⟨bp, bP⟩ →
                          ¬ DeadFormsImage.LiveRegion (Env.hctx (hideBase Γ γs) Ω₁)
                            u.toBC.lifetimes a := by
                        intro P₁ e P₂ u hbP hu hvis hnvu hcurb ⟨r, hrτ, hnd, hra⟩
                        have hrl : r ∈ (Env.hctx (hideBase Γ γs) Ω₁).live := by
                          by_contra hn
                          exact hnd (.dead rfl hn)
                        have hrh : r ∉ Ω₁.hidden := fun hz => by
                          have hm' : r ∈ Ω₁.hidden.toFinset ∩ root.toBC.lifetimes :=
                            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz,
                              Read.toBC_lifetimes_subset hu hvis hrτ⟩
                          rw [hHW.2.2.1 x root (List.mem_of_getElem? hget)] at hm'
                          exact absurd hm' (Finset.notMem_empty r)
                        have hrb : r ∈ (hideBase Γ γs).live :=
                          ((Env.hctx_live_mem_iff _ _ r).mp hrl).resolve_right hrh
                        have hrγ : r ∈ γs := Env.le_unprotAfterHide_mem hh hX
                          (fun p hp => hw.anchors_sub hrπ (List.Subperm.refl _) _ hp) hh₁
                          (hnP hh₁') hrb (hra.trans hle)
                        have hpre1 : ¬ π.IsPrefix ⟨bp, P₁⟩ := fun ⟨hp, hpr⟩ =>
                          hd.1 ⟨hp, hpr.trans (by
                            change P₁ <+: bP
                            rw [hbP]
                            exact List.prefix_append _ _)⟩
                        have hpre2 : ¬ (⟨bp, P₁⟩ : Path).IsPrefix π := by
                          rintro ⟨hp, S, hS⟩
                          change bp = π.pos at hp
                          change P₁ ++ S = π.projs at hS
                          cases S with
                          | nil =>
                              refine hd.1 ⟨hp.symm, ?_⟩
                              change π.projs <+: bP
                              rw [← hS, List.append_nil, hbP]
                              exact List.prefix_append _ _
                          | cons s S =>
                              obtain ⟨xv, vv, hbv, hvv⟩ := hvisπ
                              rw [← hp, hget] at hbv
                              obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hbv)
                              rw [← hS] at hvv
                              obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hu (s :: S)).mp hvv
                              obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvo
                              rw [hnvu s] at hc'
                              cases hc'
                        have hq : ∀ (e' : PathElem) (S : PathElems),
                            (⟨bp, P₁⟩ : Path) ≠ π ++ (e' :: S) := fun e' S he =>
                          hpre1 ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩
                        obtain ⟨x', root', hget', hvroot'⟩ :=
                          (hw.visiblePath_iff _ hq).mpr ⟨x, root, hget, hvis⟩
                        change Ω'.bindings[bp]? = _ at hget'
                        have hu' : Read root' P₁ u := by
                          cases (hw.read_disjoint (p' := ⟨bp, P₁⟩) ⟨hpre1, hpre2⟩).mpr
                              (.base hl hu) with
                          | base hl' hrd =>
                              change Ω'.lookup bp = _ at hl'
                              rw [show Ω'.lookup bp = some root' by simp [Env.lookup, hget']] at hl'
                              cases hl'
                              exact hrd
                        have hcurρ : bp < Ω₁.curFrame.bindings.length := by
                          unfold Env.OutsideCurFrame at hcurb
                          change ¬ Ω₁.curFrame.bindings.length ≤ bp at hcurb
                          omega
                        have hmem' : (BC.Binder.named x', root') ∈ Ω'.curFrame.bindings :=
                          List.mem_of_getElem? (by
                            rw [Env.curFrame_bindings_getElem?
                              (by rw [hw.curFrame_bindings_length]; exact hcurρ)]
                            exact hget')
                        exact hviews x' root' hmem' r (Read.toBC_lifetimes_subset hu' hvroot' hrτ)
                          hrγ
                      /- round m220B: the current frame is excluded (the live region by
                         `hnoLive`; the fold outcome of the link is `InsideFoldedHidingChain`,
                         against `hnifhc`), so #8's residue `Env.foldHide8_residue_TODO` is gone -/
                      have hob : Ω₁.OutsideCurFrame ⟨bp, bP⟩ := by
                        rcases hR8 with hout | ⟨Q, e, S, y, hbP, hvQ, hy, hnvy, hlr⟩
                        · exact hout
                        · by_contra hcurb
                          exact hnoLive Q e S y hbP hy hvQ hnvy hcurb hlr
                      /- Round m31: outside the current frame, the live half of
                         `outer_prot_forms` (`α₀` hidden, protected, neither frozen nor
                         frozen-reached: `hlost`). -/
                      have hq : ∀ (e : PathElem) (S : PathElems),
                          (⟨bp, bP⟩ : Path) ≠ π ++ (e :: S) := fun e S he =>
                        hd.1 ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩
                      have hnv₁ : ¬ Ω₁.VisiblePath ⟨bp, bP⟩ := fun hv =>
                        hnv ((hw.visiblePath_iff _ hq).mpr hv)
                      exact ((hcons₁ ▸ hinv₁.outerProtKillForms :
                            Env.OuterProtKillForms D Δ (hideBase Γ γs) Ω₁) ⟨bp, bP⟩ ℓ α₀ a
                          τ_p_0 τ_p w hr₀ hnifhc hob hnv₁ (List.mem_toFinset.mpr hh₁) hP
                          hlost).mono (hWK₀.kill _)
            have hdeadOut : α = none → Ω₁.OutsideCurFrame ⟨bp, bP⟩ →
                HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p := by
              rintro rfl hob
              rcases (hcons₁ ▸ hinv₁.deadFormsOuter : Env.DeadFormsOuter D Δ (hideBase Γ γs) Ω₁)
                  _ ℓ α₀ τ_p_0 τ_p w hr₀ hnifhc hob with h | hfz
              · exact h.mono hWK₀
              · exact absurd hfz hlost
            refine ⟨hdeadOut, fun hα => ?_⟩
            by_cases hgood : ∃ β P C, Ω₁.BCHeaderAt D ⟨bp, bP⟩ β P C ∧
                BC.Subtype D Δ.toBC (Env.hctx (hideBase Γ γs) Ω₁) ∅ C P
            · obtain ⟨β, P, C, hhc, hCP⟩ := hgood
              have hle : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω₁)
                  ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some α₀)) :=
                hWK₀.trans (BC.Ctx.Le.kill_self _ _)
              exact Env.headerForm_initDead hwf₁.toWellFormed hr₀ hhc hle
                (BC.LftDead.killed _ _) (hCP.mono hle)
            · exact hres (fun β P C hhc hCP => hgood ⟨β, P, C, hhc, hCP⟩) hα
          refine ⟨fun hl => ?_, hrest.2⟩
          by_cases hα : α = none
          · by_cases hcb : Ω₁.OutsideCurFrame π_b
            · exact hrest.1 hα hcb
            · exact hdeadCur (.emptyDead hα) hcb
          · exact (hIFNH hα (hl.resolve_left hα)).elim
      have hsubL : α₀ ∈ Ω₁.hidden.toFinset \ Env.prot (hideBase Γ γs) Ω₁ ∨
          (Ω₁.OutsideCurFrame π_b ∧ α₀ ∉ (hideBase Γ γs).frozen ∪ Ω₁.hidden.toFinset) := by
        by_cases hh' : α₀ ∈ Ω₁.hidden
        · exact .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh', hP⟩)
        · rcases hsub with h | ⟨ho, hnf⟩
          · exact absurd h hh'
          · exact .inr ⟨ho, by simp [hnf, hh']⟩
      obtain ⟨hn, hs⟩ := hf π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr₀,
        fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv), hsubL,
        fun hi => hfold (Env.InsideFoldedHidingChain.transport
          (Env.chain_mono (fun x hx => (hmemH x).mpr (.inl hx))
            (hw.anchors_sub hrπ (List.Subperm.refl _)) α₀)
          (fun β hiβ => hiβ.write_disjoint hw hvisπ hd) hi)⟩
      have hWK : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω₁)
          (Env.hctx (Γ.kill γs.toFinset) Ω') :=
        Env.hctx_le (by rw [hextK]; exact BC.Ctx.Le.refl _) fun _ _ h _ =>
          .inl (hw.anchors_sub hrπ (List.Subperm.refl _) _ h)
      exact ⟨fun hα => (hn (hα.imp_right (hw.insideFoldedNotHiding_iff π_b hqext).mp)).mono hWK,
        fun hα => (hs hα).mono (hWK.kill _)⟩
    · have hα₀ : α₀ ∈ γs ∧ α₀ ∉ Ω₁.hidden ∧ ¬ Ω₁.OutsideCurFrame π_b := by
        simp only [not_or, not_and, not_not] at hsub
        obtain ⟨hnh, hfr⟩ := hsub
        have hγ : α₀ ∈ γs → ¬ Ω₁.OutsideCurFrame π_b := fun hγ ho =>
          (Finset.eq_empty_iff_forall_notMem.mp hh.notFrozen α₀)
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ,
              (hh.base_frozen ▸ hfr ho)⟩)
        rcases hcond with hc | ⟨ho, hnf⟩
        · rcases (hmemH α₀).mp hc with hc | hc
          · exact absurd hc hnh
          · exact ⟨hc, hnh, hγ hc⟩
        · exact absurd (hfrz ▸ hfr ((hout.mp ho))) hnf
      exact fold_hide_frozenKillSteps_new hinjective hh hinv₁ hend₁ hdvp hrπ hw hmemH hvisπ
        hcurπ hviews hr hnv hcond hfold (Or.inr hα₀) hnP hpass hcons'
  · exact fold_hide_frozenKillSteps_new hinjective hh hinv₁ hend₁ hdvp hrπ hw hmemH hvisπ
      hcurπ hviews hr hnv hcond hfold (Or.inl ⟨S, hS⟩) hnP hpass hcons'
  · rw [hπ] at hvis'
    exact absurd ((hr.visiblePath_append S).mp hvis').1 hnv

/-- **F‴ₕ after the fold at the current-frame subjects that lost their protection** (round m287A,
    FOLD-FVH of `reports/bc3-wI-m281.md` cp. 3 with `reports/bc3-wC-m283.md` correction 3): a live
    borrow of the current frame, at a path BC does not see, off the folds hiding its chain, whose
    hidden initial lifetime `α₀` was protected before the fold and is not after it, keeps its
    kill-step at its VIEW `a`. The routes of `fold_hide_frozenKillSteps`'s protection-lost branch,
    each of which builds the kill-step at the view before weakening it to `α₀` there: the forget
    route, a dead view, an anonymous binding, a forgettability blocker, the PMB/CMB content
    (`FoldExLink.form_live_fromVisible_link`, its first outcome); a pinnable position is excluded by
    the pass, a position inside the new folded value is exempt (the chain lifetime `γ ∈ γ⃗`). No
    header route is needed (the content routes do not read the header). -/
theorem fold_hide_fksVHCur_m287A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₁ : Env}
    {σ : SymbolicId → SymbolicId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Env.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbolicIds σ))
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {αs' : List (Option Lifetime)} {θ'₀ : BC.Ty} {υs : List Value} {Ω' : Env}
    (hrπ : EnvRead Ω₁ π (.adt T n true none τs υs [] none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some (αs', θ'₀)) τs' υs γs none false) Ω')
    (hviews : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∉ γs)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) (hvisπ : Ω₁.VisiblePath π)
    (hpass : Env.FoldPinnedOutside (Γ.kill γs.toFinset) Ω' π)
    (hcons' : ∀ b v, (b, v) ∈ Ω'.bindings → v.ConsHidesNothing)
    (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hr : EnvRead Ω' π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hcurb : ¬ Ω'.OutsideCurFrame π_b) (hnv : ¬ Ω'.VisiblePath π_b) (hh₁ : α₀ ∈ Ω₁.hidden)
    (hP : α₀ ∈ Env.prot (hideBase Γ γs) Ω₁)
    (hnP : α₀ ∉ Env.prot (Γ.kill γs.toFinset) Ω') (hfold : ¬ Ω'.InsideFoldedHidingChain π_b α₀) :
    HasType D Δ ((Env.hctx (Γ.kill γs.toFinset) Ω').killOpt (some a)) ∅ w τ_p := by
  have hextK : (Γ.kill γs.toFinset).extend Ω'.hidden [] =
      (hideBase Γ γs).extend Ω₁.hidden [] := hh.kill_extend hmemH
  have hlen := hw.curFrame_bindings_length
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
    hcons₁ ▸ hinv₁.core.wellFormedAndLive
  have hanon₁ : Env.AnonDroppable D Δ (Env.hctx (hideBase Γ γs) Ω₁) Ω₁ :=
    hcons₁ ▸ hinv₁.core.anonDroppable
  have hHW : Env.HiddenWf (hideBase Γ γs) Ω₁ := hcons₁ ▸ hinv₁.hiddenWf
  have hWK₀ : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω₁)
      (Env.hctx (Γ.kill γs.toFinset) Ω') :=
    Env.hctx_le (by rw [hextK]; exact BC.Ctx.Le.refl _) fun _ _ h _ =>
      .inl (hw.anchors_sub hrπ (List.Subperm.refl _) _ h)
  have hh₁' : α₀ ∈ Ω'.hidden := (hmemH α₀).mpr (.inl hh₁)
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ | ⟨S, hπ, -⟩
  rotate_left
  · /- inside the new folded value: exempt through the chain lifetime of `γ⃗` -/
    exfalso
    cases S with
    | nil => cases Read.det hRS (.base rfl rfl)
    | cons e S =>
        rcases fold_prot_or_chain hh hrπ hw hmemH
            (by simp [Value.anchorList, Value.folds, foldAnchors]) hP with hp' | ⟨γ, hγ, hγc⟩
        · exact hnP hp'
        · exact hfold ⟨π, e, S, T, n, some (αs', θ'₀), τs', υs, γs, none, false,
            by rw [hS]; rfl, by rw [hS]; rfl, hw.read_written, .inr ⟨γ, hγ, hγc⟩⟩
  · /- strictly above the folded place: visible -/
    exfalso
    have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
    rw [hπ] at hvis'
    exact hnv ((hr.visiblePath_append S).mp hvis').1
  /- off the folded place: the routes at the view -/
  have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
    hd.1 ⟨by rw [he]; rfl, by
      rw [he]
      exact List.prefix_append _ _⟩
  have hnifhc : ¬ Ω₁.InsideFoldedHidingChain π_b α₀ := fun hi =>
    hfold (Env.InsideFoldedHidingChain.transport
      (Env.chain_mono (fun x hx => (hmemH x).mpr (.inl hx))
        (hw.anchors_sub hrπ (List.Subperm.refl _)) α₀)
      (fun β hiβ => hiβ.write_disjoint hw hvisπ hd) hi)
  have hcurb₀ : ¬ Ω₁.OutsideCurFrame π_b := fun ho => hcurb (by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hlen])
  have hdeadCur : BC.LftDead ((hideBase Γ γs).extend Ω₁.hidden []) (some a) →
      ¬ Ω₁.OutsideCurFrame π_b →
      HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') ∅ w τ_p := by
    intro hdeadH hcurb₀
    have hD := hwf₁.declsWf
    have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
      ((hwf₁.bindingsWf q hq).weak hD).toBCWF
    have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
    have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun x τ hq =>
      BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ x τ hq)
    have hh₀ : HideCtx (hideBase Γ γs) [] :=
      ⟨by simp, by simp, fun _ _ _ => by simp⟩
    have hcurρ : π_b.pos < Ω₁.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcurb₀
      omega
    have hdead₀ : BC.LftDead ((Env.hctx (hideBase Γ γs) Ω₁).kill
        ([] : List Lifetime).toFinset) (some a) := by
      rw [List.toFinset_nil, BC.LftCtx.killSet_empty]
      exact BC.LftDead.hctx_iff.mpr hdeadH
    obtain ⟨⟨bp, bP⟩, hrb⟩ : ∃ π', π' = π_b := ⟨_, rfl⟩
    subst hrb
    have hk₀ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).kill
        ([] : List Lifetime).toFinset) ∅ w τ_p := by
      cases hr₀ with
      | base hl hrd =>
          obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
          change root = _ at hroot
          subst hroot
          have hρ : EnvRead Ω₁ ⟨bp, []⟩ root := .base hl (.base rfl rfl)
          cases b with
          | named x =>
              exact hinv₁.mutBorrow_killSetW_of_visible hh₀ hall₀ hρ
                ⟨x, root, hget, Value.visibleAlong_nil root⟩ hcurρ (by simp) hrd hdead₀
          | anon =>
              exact hinv₁.mutBorrow_killSetW_of_endable hh₀ hρ (.inr ⟨rfl, hget⟩) hrd
                hdead₀
    rw [List.toFinset_nil, BC.LftCtx.killSet_empty] at hk₀
    exact hk₀.mono hWK₀
  by_cases hroute : Ω₁.ForgetRoute π_b
  · exact (hroute.mutBorrow_kill hwf₁.toWellFormed hanon₁ hr₀).mono (hWK₀.kill _)
  by_cases hvar : PathElem.var ∈ π_b.projs
  · -- below a type variable: the value there is frozen, a hidden lifetime is not
    exfalso
    have hfr : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).Frozen (hideBase Γ γs) :=
      (show Env.VarPayloadsFrozen _ Ω₁ by simpa [Env.consAnonList] using
        hinv₁.varFrozen).envRead_frozen_of_underVar hr₀ hvar
    have hm : α₀ ∈ Ω₁.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh₁,
        BC.LftCtx.live_sub_lifetimes _ α₀ ((hideBase Γ γs).frozenLive hfr.1)⟩
    rw [hHW.2.1] at hm
    simp at hm
  by_cases hdeadH : BC.LftDead ((hideBase Γ γs).extend Ω₁.hidden []) (some a)
  · exact BC.Subtype.kill_mono (some a) (hdeadCur hdeadH hcurb₀)
  obtain ⟨⟨bp, bP⟩, hrb⟩ : ∃ π', π' = π_b := ⟨_, rfl⟩
  subst hrb
  obtain ⟨b, root, hget, hrr⟩ : ∃ b root, Ω₁.bindings[bp]? = some (b, root) ∧
      Read root bP (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    cases hr₀ with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
        change root = _ at hroot
        subst hroot
        exact ⟨b, _, hget, hrd⟩
  cases b with
  | anon =>
      have hvar' : ∀ e ∈ bP, e ≠ .var := fun e he hev => hvar (hev ▸ he)
      have hk := hinv₁.core.anonDroppable_forms (List.mem_of_getElem? hget) hvar' hrr
      rw [hcons₁] at hk
      exact hk.mono (hWK₀.kill _)
  | named x =>
      /- below a forgettability blocker: the blocker's own `Forgettable` at the view -/
      by_cases hB : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y c : Value),
          bP = P₁ ++ e :: P₂ ∧ Read root P₁ y ∧ y.forgetSourceAt e = some c
      · obtain ⟨P₁, e, P₂, y, c, hbP, hy, hc⟩ := hB
        have hvar' : ∀ e' ∈ P₂, e' ≠ .var := fun e' he' hev => hvar (by
          change PathElem.var ∈ bP
          rw [hbP, ← hev]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ he'))
        rw [hbP] at hrr
        obtain ⟨y', hy', hrest⟩ := Read.split hrr
        obtain rfl := Read.det hy' hy
        obtain ⟨d, hd', hrd'⟩ := Read.cons_iff.mp hrest
        rw [Value.childAt_of_forgetSourceAt hc] at hd'
        cases hd'
        exact (Env.blockerForgettable_killStep hwf₁.toWellFormed hget hy hc hvar' hrd').mono
          (hWK₀.kill _)
      /- pinnable: the pass put it below the folded place -/
      by_cases hpin' : Ω'.PinnablePath α₀ ⟨bp, bP⟩
      · obtain ⟨S, hS⟩ := hpass ⟨bp, bP⟩ ℓ α₀ (some a) τ_p_0 τ_p w hr
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh₁', hnP⟩) hnv hpin'
        exact absurd ⟨by rw [hS]; rfl, by rw [hS]; exact List.prefix_append _ _⟩ hd.1
      /- below a PMB/CMB content: the link's first outcome is at the view -/
      have hD := hwf₁.declsWf
      have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
        ((hwf₁.bindingsWf q hq).weak hD).toBCWF
      have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
      have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun q hq hmq =>
        BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ q hq hmq)
      have hX : ∀ z ∈ Ω₁.hidden, z ∉ (hideBase Γ γs).live := hHW.not_live
      have hl : Ω₁.lookup bp = some root := by simp [Env.lookup, hget]
      have hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω₁) (some a) (some α₀) :=
        hwf₁.toWellFormed.view_le_init (.base (π := ⟨bp, bP⟩) hl hrr)
      have hnoLive : ∀ P₁ e P₂ u, bP = P₁ ++ e :: P₂ → Read root P₁ u →
          root.VisibleAlong P₁ → (∀ e', u.visibleChildAt e' = none) →
          ¬ Ω₁.OutsideCurFrame ⟨bp, bP⟩ →
          ¬ DeadFormsImage.LiveRegion (Env.hctx (hideBase Γ γs) Ω₁)
            u.toBC.lifetimes a := by
        intro P₁ e P₂ u hbP hu hvis hnvu hcurb ⟨r, hrτ, hnd, hra⟩
        have hrl : r ∈ (Env.hctx (hideBase Γ γs) Ω₁).live := by
          by_contra hn
          exact hnd (.dead rfl hn)
        have hrh : r ∉ Ω₁.hidden := fun hz => by
          have hm' : r ∈ Ω₁.hidden.toFinset ∩ root.toBC.lifetimes :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz,
              Read.toBC_lifetimes_subset hu hvis hrτ⟩
          rw [hHW.2.2.1 x root (List.mem_of_getElem? hget)] at hm'
          exact absurd hm' (Finset.notMem_empty r)
        have hrb : r ∈ (hideBase Γ γs).live :=
          ((Env.hctx_live_mem_iff _ _ r).mp hrl).resolve_right hrh
        have hrγ : r ∈ γs := Env.le_unprotAfterHide_mem hh hX
          (fun p hp => hw.anchors_sub hrπ (List.Subperm.refl _) _ hp) hh₁
          hnP hrb (hra.trans hle)
        have hpre1 : ¬ π.IsPrefix ⟨bp, P₁⟩ := fun ⟨hp, hpr⟩ =>
          hd.1 ⟨hp, hpr.trans (by
            change P₁ <+: bP
            rw [hbP]
            exact List.prefix_append _ _)⟩
        have hpre2 : ¬ (⟨bp, P₁⟩ : Path).IsPrefix π := by
          rintro ⟨hp, S, hS⟩
          change bp = π.pos at hp
          change P₁ ++ S = π.projs at hS
          cases S with
          | nil =>
              refine hd.1 ⟨hp.symm, ?_⟩
              change π.projs <+: bP
              rw [← hS, List.append_nil, hbP]
              exact List.prefix_append _ _
          | cons s S =>
              obtain ⟨xv, vv, hbv, hvv⟩ := hvisπ
              rw [← hp, hget] at hbv
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hbv)
              rw [← hS] at hvv
              obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hu (s :: S)).mp hvv
              obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvo
              rw [hnvu s] at hc'
              cases hc'
        have hq : ∀ (e' : PathElem) (S : PathElems),
            (⟨bp, P₁⟩ : Path) ≠ π ++ (e' :: S) := fun e' S he =>
          hpre1 ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩
        obtain ⟨x', root', hget', hvroot'⟩ :=
          (hw.visiblePath_iff _ hq).mpr ⟨x, root, hget, hvis⟩
        change Ω'.bindings[bp]? = _ at hget'
        have hu' : Read root' P₁ u := by
          cases (hw.read_disjoint (p' := ⟨bp, P₁⟩) ⟨hpre1, hpre2⟩).mpr
              (.base hl hu) with
          | base hl' hrd =>
              change Ω'.lookup bp = _ at hl'
              rw [show Ω'.lookup bp = some root' by simp [Env.lookup, hget']] at hl'
              cases hl'
              exact hrd
        have hcurρ : bp < Ω₁.curFrame.bindings.length := by
          unfold Env.OutsideCurFrame at hcurb
          change ¬ Ω₁.curFrame.bindings.length ≤ bp at hcurb
          omega
        have hmem' : (BC.Binder.named x', root') ∈ Ω'.curFrame.bindings :=
          List.mem_of_getElem? (by
            rw [Env.curFrame_bindings_getElem?
              (by rw [hw.curFrame_bindings_length]; exact hcurρ)]
            exact hget')
        exact hviews x' root' hmem' r (Read.toBC_lifetimes_subset hu' hvroot' hrτ)
          hrγ
      by_cases hPC : ∃ P₁ e P₂ u c τ_c, bP = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
          PinnedFormSteps.PinnedStored u c τ_c ∧
          Read c P₂ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
      · obtain ⟨P₁, e, P₂, u, c, τ_c, hbP, hu, hst, hrc⟩ := hPC
        rcases DeadFormsImage.Read.split_firstInvisible_fbf hrr with hva |
            ⟨Q, e₁, S, y, d, hQS, hvQ, hy, hd', hdv, hds⟩
        · exfalso
          rw [hbP] at hva
          obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hu (e :: P₂)).mp hva
          obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvo
          rcases hst with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ |
              ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, rfl⟩
          · simp [Value.visibleChildAt] at hc'
          · simp [Value.visibleChildAt] at hc'
        · rcases FoldExLink.form_live_fromVisible_link (π := ⟨bp, bP⟩)
              hwf₁.toWellFormed hHW hwf₁.allLive hall₀ hget hcurb₀ hQS
              hvQ hy hd' hds hle (hHW.2.2.1 x root (List.mem_of_getElem? hget))
              (fun e' he' heq => hvar (heq ▸ he'))
              (fun P₁' e' P₂' y' d' hs hy' hsrc => hB ⟨P₁', e', P₂', y', d', hs, hy', hsrc⟩)
            with hk | hreg | hfc
          · exact hk.mono (hWK₀.kill _)
          · exact absurd hreg (hnoLive Q e₁ S y hQS hy hvQ
              (DeadFormsImage.Value.noVisibleChild_fbf hd' hdv) hcurb₀)
          · exact absurd hfc hnifhc
      · /- no PMB/CMB content entered: the path is pinnable in `Ω'`, against
           `hpin'` -/
        exfalso
        obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
        obtain ⟨u₀, hu₀⟩ := hw.binder_back hb'
        rw [hget] at hu₀
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hu₀)
        have hmem' : (BC.Binder.named x, root') ∈ Ω'.bindings :=
          List.mem_of_getElem? hb'
        have hl' : Ω'.lookup bp = some root' := by simp [Env.lookup, hb']
        refine hpin' ⟨x, root', hb', fun P₁ e P₂ y hsplit hy hblk => ?_⟩
        change bP = P₁ ++ e :: P₂ at hsplit
        rcases EnvWrite.read_cases hw (EnvRead.base (π := ⟨bp, P₁⟩) hl' hy) with
          ⟨-, hr₁⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, old, hold, hwo⟩
        · obtain ⟨b₁, r₁, hb₁, hy₁⟩ := EnvRead.iff_bindings.mp hr₁
          rw [hget] at hb₁
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
          have hrr' := hrr
          rw [hsplit] at hrr'
          obtain ⟨y', hy', hrest⟩ := Read.split hrr'
          obtain rfl := Read.det hy' hy₁
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
          rcases Value.pinBlocks_childAt hblk hc with hfs | ⟨τ_c, hst⟩ |
              ⟨T₁, n₁, cons₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, rfl, η, hη, hHη⟩
          · exact hB ⟨P₁, e, P₂, _, c, hsplit, hy₁, hfs⟩
          · exact hPC ⟨P₁, e, P₂, _, c, τ_c, hsplit, hy₁, hst, hrc⟩
          · cases cons₁ with
            | false =>
                refine hfold ⟨⟨bp, P₁⟩, e, P₂, T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁,
                  rfl, hsplit, .base hl' hy, ?_⟩
                rcases hHη with rfl | hch
                · exact .inl hη
                · exact .inr ⟨η, hη, hch⟩
            | true =>
                have hnil := hcons' _ _ hmem' P₁ T₁ n₁ hdr₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ hy
                subst hnil
                simp at hη
        · have hpos : bp = π.pos := congrArg Path.pos hS
          have hS' : P₁ = π.projs ++ S := congrArg Path.projs hS
          refine hd.1 ⟨hpos.symm, ?_⟩
          change π.projs <+: bP
          rw [hsplit, hS', List.append_assoc]
          exact List.prefix_append _ _
        · have hpos : π.pos = bp := congrArg Path.pos hS
          have hprj : π.projs = P₁ ++ S := congrArg Path.projs hS
          obtain ⟨xv, vv, hbv, hvv⟩ := hvisπ
          rw [hpos, hget] at hbv
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hbv)
          obtain ⟨b₁, r₁, hb₁, hold'⟩ := EnvRead.iff_bindings.mp hold
          rw [hget] at hb₁
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
          obtain ⟨s₀, S₀, rfl⟩ := List.exists_cons_of_ne_nil hSne
          rw [hprj] at hvv
          obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hold' (s₀ :: S₀)).mp hvv
          obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvo
          have hblk' : old.PinBlocks _ := ((Write.head_cons hwo).1 _).mp hblk
          obtain ⟨T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, rfl, η, hη, -⟩ :=
            Value.pinBlocks_visibleChildAt hblk' hc'
          have hnil := ((hwf₁.bindingsWf _ (List.mem_of_getElem? hget)).consHidesNothing
            hD) P₁ T₁ n₁ hdr₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ hold'
          subst hnil
          simp at hη

/-- **Reorg-Fold hiding `γ⃗ ≠ []`, after the pin pass**: from an environment `Ω₁` reached from
    `Ω` by policy P's pins (`fold_hide_pinsA`) and the rest of the pass (`fold_pass_aux`), the
    transfer of BC's fold (`fold_transfer`) and LLBCα Reorg-Fold with the move of `sim_inv` to
    `kill(Γ, γ⃗)` (`fold_hide_sim`). The fold's write is exposed (at the place of BC's fold),
    and the result namespace agrees with `σ` on `S`, for the framed simulation of a callee body. -/
theorem reorganization_fold_hide_sim_of_pass {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path}
    {τ τ' : BC.Ty} {γs : List Lifetime} (S : Finset SymbolicId)
    (hinjective : Function.Injective σ) (hh : HideCtx Γ γs)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .mut τ π)
    (hfold : BC.Fold D Δ.toBC Γ γs τ τ')
    (hend : BC.Env.Endable D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ))
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds σ) π τ' Ω_r')
    (hvalid : BC.Env.ValidLifetimes (Γ.kill γs.toFinset) Ω_r')
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁) (hto₁ : Ω₁.toBC = Ω.toBC)
    (hhid₁ : Ω₁.hidden = Ω.hidden) (hanc₁ : ∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors)
    (hpA : Env.DeadVisiblePinnedP (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) Ω₁)
    (hdone : Ω₁.FoldPassDone (fun a => (a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) ∧
        ¬ Ω₁.ProtAfterHide Γ γs a)
      (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
        ∃ S : PathElems, π_b = π_U ++ S)) :
    ∃ (Ω' : Env) (σ' : SymbolicId → SymbolicId) (π_l : Path) (T : String) (n : Nat)
      (τs τs' : List BC.Ty) (αs' : List (Option Lifetime)) (υs : List Value),
      Reorg D Δ (hideBase Γ γs) Ω₁ (Γ.kill γs.toFinset) Ω' ∧
      Env.SimInvariant D Δ (Γ.kill γs.toFinset) [] Ω' ∧
      Function.Injective σ' ∧ (∀ s ∈ S, σ' s = σ s) ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' ∧
      Place (hideBase Γ γs) Ω₁ p .mut (.adt T n true none τs υs [] none false) π_l ∧
      EnvWrite Ω₁ π_l (.adt T n false
        (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false) Ω' := by
  let A : Lifetime → Prop := fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
    (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a
  have hdvp : Env.DeadVisiblePinned γs Ω₁ := fun π ℓ α₀ a b c h1 h2 h3 hγ =>
    hpA π ℓ α₀ a b c h1 h2 h3 (.inl hγ)
  have hAc : ∀ a γ, γ ∈ γs → Relation.TransGen
      (fun x y => (x, y) ∈ Ω₁.anchors ∧ (x ∈ Ω₁.hidden ∨ x ∈ γs)) γ a → A a := by
    intro a γ hγ hc
    refine .inr ⟨γ, hγ, ?_⟩
    induction hc with
    | single hxy => exact .single ⟨(hanc₁ _).mp hxy.1, hhid₁ ▸ hxy.2⟩
    | tail _ hxy ih => exact ih.tail ⟨(hanc₁ _).mp hxy.1, hhid₁ ▸ hxy.2⟩
  have hend₁ : BC.Env.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbolicIds σ) := by
    simpa only [Env.toBCWithSymbolicIds, hto₁] using hend
  have hσ₁ : Ω₁.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds σ := by
    simp only [Env.toBCWithSymbolicIds, hto₁]
  obtain ⟨η, hηS⟩ := exists_namespace_permutation hinjective (Ω₁.symbolicIds ∪ S)
  have hη₁ : Ω₁.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
    (Ω₁.toBCWithSymbolicIds_congr_of_symbolicIds
      (fun s hs => hηS s (Finset.mem_union_left _ hs))).trans hσ₁
  rw [← hη₁] at hacc hwrite
  obtain ⟨π_l, T, n, τs, τs', αs', υs, Ω', hpl, hm, hu, hn, hfv, hw, hυv, hτ'v, hτs', hres⟩ :=
    fold_transfer η hh hinv₁ hacc hfold hwrite hvalid
  have hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs := by
    intro x w hm' a ha hγ
    have hmem : (x, w.toBC.substSymbolicIds η) ∈ Ω_r'.bindings := by
      rw [← hres]
      simp only [Env.toBCWithSymbolicIds, Env.toBC, BC.Env.substSymbolicIds, bindingsToBC]
      exact List.mem_map.mpr ⟨(x, w.toBC), List.mem_filterMap.mpr ⟨_, hm', rfl⟩, rfl⟩
    have hv := (allValidLifetimes_substSymbolicIds _ _ _).mp (hvalid _ _ hmem)
    exact hh.not_live_kill hγ (BC.Ty.lifetimes_allLive hv a ha)
  have hrπ : EnvRead Ω₁ π_l (.adt T n true none τs υs [] none false) := by
    cases hpl with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  have hcurπ : ¬ Ω₁.OutsideCurFrame π_l := by
    have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hpos := hpl.findVarPos_of_closed (hcons ▸ hinv₁.closedCycles)
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hpos
    unfold Env.OutsideCurFrame
    omega
  /- the pass, after the fold: a pinnable, invisible borrow with a hidden, unprotected initial
     lifetime off the new folded value was one of the source with its initial lifetime in `A` -/
  have hpass : (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) →
      Env.FoldPinnedOutside (Γ.kill γs.toFinset) Ω' π_l := by
    intro hmemH π_b ℓ α₀ α τ0 τp w hrb hsub hnv hpin
    by_cases hin : ∃ S : PathElems, π_b = π_l ++ S
    · exact hin
    obtain ⟨hα₀, hnp⟩ := Finset.mem_sdiff.mp hsub
    have hnoext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π_l ++ (e :: S) :=
      fun e S he => hin ⟨e :: S, he⟩
    have hvisπ : Ω₁.VisiblePath π_l := by
      have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
      have hpos := hpl.findVarPos_of_closed (hcons ▸ hinv₁.closedCycles)
      exact Env.visiblePath_of_mutable hpos hm hu hn
    have hr₀ : EnvRead Ω₁ π_b (.mutBorrow ℓ α₀ α τ0 τp w) := by
      rcases EnvWrite.read_cases hw hrb with ⟨-, h⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, -, -, -, -⟩
      · exact h
      · exact (hin ⟨S, hS⟩).elim
      · have hvis' : Ω'.VisiblePath π_l := (hw.visiblePath_iff π_l (fun e S he => by
          have h' : π_l.projs = π_l.projs ++ e :: S := congrArg Path.projs he
          simp at h')).mpr hvisπ
        rw [hπ] at hvis'
        exact absurd ((hrb.visiblePath_append S).mp hvis').1 hnv
    have hnv₀ : ¬ Ω₁.VisiblePath π_b := fun h => hnv ((hw.visiblePath_iff π_b hnoext).mpr h)
    have hanc' : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω₁.anchors :=
      hw.anchors_iff_of_anchorList hrπ (by simp [Value.anchorList, Value.folds, foldAnchors])
    have hpin₀ : Ω₁.PinnablePath α₀ π_b := by
      obtain ⟨x, root, hb', hal⟩ := hpin
      obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb'
      refine ⟨x, root₀, hb₀, ?_⟩
      have hal₀ := EnvWrite.pinnableAlong_off (a := π_l.pos) (Q := π_l.projs) (k := π_b.pos)
        (root₀ := root₀)
        (P := π_b.projs) hw
        (by simp [Env.lookup, hb']) (by simp [Env.lookup, hb₀])
        (fun S hk hP => hin ⟨S, by
          obtain ⟨pb, Pb⟩ := π_b
          obtain ⟨pl, Pl⟩ := π_l
          simp only at hk hP
          subst hk hP
          rfl⟩)
        (by cases hrb with
            | base hl hrd =>
                simp only [Env.lookup, hb', Option.map_some, Option.some.injEq] at hl
                subst hl
                exact hrd) hal
      intro P₁ e P₂ u hP hu hblk
      exact hal₀ P₁ e P₂ u hP hu (hblk.of_imp fun η hη => hη.imp_right fun hc =>
        Env.chain_mono (fun z hz => (hmemH z).mpr (.inl hz)) (fun q hq => (hanc' q).mpr hq)
          α₀ hc)
    have hA : A α₀ := by
      rcases (hmemH α₀).mp (List.mem_toFinset.mp hα₀) with hah | hγ
      · have hp := (hinv₁.hiddenPinned2.real : Env.HiddenPinned2 (hideBase Γ γs) Ω₁)
          π_b ℓ α₀ α τ0 τp w hr₀ hpin₀ hah
        rcases fold_prot_or_chain hh hrπ hw hmemH
            (by simp [Value.anchorList, Value.folds, foldAnchors]) hp with hp' | ⟨γ, hγs, hγc⟩
        · exact (hnp hp').elim
        · have hconv : ∀ y z, Relation.TransGen (Env.ChainStep Ω') y z →
              Relation.TransGen (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) y z := by
            intro y z h
            induction h with
            | single hxy =>
                exact .single ⟨(hanc₁ _).mp ((hanc' _).mp hxy.1),
                  ((hmemH _).mp hxy.2).imp_left (hhid₁ ▸ ·)⟩
            | tail _ hxy ih =>
                exact ih.tail ⟨(hanc₁ _).mp ((hanc' _).mp hxy.1),
                  ((hmemH _).mp hxy.2).imp_left (hhid₁ ▸ ·)⟩
          exact .inr ⟨γ, hγs, hconv _ _ (Env.mem_chain.mp hγc)⟩
      · exact .inl hγ
    -- `α₀` is not protected after the fold (R6.1 selection): the fold adds no anchor pair
    have hnp₁ : ¬ Ω₁.ProtAfterHide Γ γs α₀ := by
      rintro ⟨ζ, hζ, hc⟩
      have hconv : ∀ y z, Relation.TransGen
          (fun ζ η => (ζ, η) ∈ Ω₁.anchors ∧ (η ∈ Ω₁.hidden ∨ η ∈ γs)) y z →
          Relation.TransGen Ω'.AnchorStep y z := by
        intro y z h
        induction h with
        | single h => exact .single ⟨(hanc' _).mpr h.1, (hmemH _).mpr h.2⟩
        | tail _ h ih => exact ih.tail ⟨(hanc' _).mpr h.1, (hmemH _).mpr h.2⟩
      exact hnp (Env.mem_reach.mpr ⟨ζ, hζ, hconv _ _ hc⟩)
    exact hdone π_b ℓ α₀ α τ0 τp w hr₀ ⟨hA, hnp₁⟩ hnv₀ hpin₀ π_l _ hpl
  obtain ⟨hr₂, hinv₂⟩ := fold_hide_sim hh hinv₁ hpl hm hu hn hfv hw hυv hτ'v hτs' hviews hdvp
    (fun hmH hv hc => fold_hide_frozenKillSteps hinjective hh hinv₁ hend₁ hdvp hrπ hw hcurπ
      hviews hmH hv (hpass hmH) hc) A hpA hAc hpass
    /- round m287A (FOLD-FVH): F‴ₕ at the current-frame subjects that lost their protection -/
    (fun hmH hv hc => fold_hide_fksVHCur_m287A hinjective hh hinv₁ hend₁ hrπ hw hviews hmH hv
      (hpass hmH) hc)
  exact ⟨Ω', η, π_l, T, n, τs, τs', αs', υs, hr₂, hinv₂, η.injective,
    fun s hs => hηS s (Finset.mem_union_right _ hs), hres, hpl, hw⟩

/-- **Reorg-Fold hiding `γ⃗ ≠ []`, from the base context `Γ₀ = hideBase(Γ, γ⃗)`.** The caller
    has already moved the invariant from `Γ` to the equivalent `Γ₀` (Reorg-Equiv), whose
    killing of `γ⃗` is BC's `kill(Γ, γ⃗)` (`HideCtx.base_kill`): policy P's pins
    (`fold_hide_pins`), the transfer of BC's fold to LLBCα (`fold_transfer`), and LLBCα
    Reorg-Fold with the move of `sim_inv` to `kill(Γ, γ⃗)` (`fold_hide_sim`). -/
theorem reorganization_fold_hide_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path} {τ τ' : BC.Ty}
    {γs : List Lifetime}
    (hinjective : Function.Injective σ) (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .mut τ π)
    (hfold : BC.Fold D Δ.toBC Γ γs τ τ')
    (hend : BC.Env.Endable D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ))
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds σ) π τ' Ω_r')
    (hvalid : BC.Env.ValidLifetimes (Γ.kill γs.toFinset) Ω_r') :
    ∃ Ω', Reorg D Δ (hideBase Γ γs) Ω (Γ.kill γs.toFinset) Ω' ∧
      Env.SimInvariant D Δ (Γ.kill γs.toFinset) [] Ω' ∧
      (∃ σ' : SymbolicId → SymbolicId, Function.Injective σ' ∧
        Ω'.toBCWithSymbolicIds σ' = Ω_r') := by
  /- Policy P's pins before the fold (v16 §6.3 T1b/T1c, visible part): the visible dead borrows
     whose initial lifetime is in `γ⃗` or anchored through `γ⃗` (it may lose its protection) -/
  let A : Lifetime → Prop := fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
    (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a
  obtain ⟨Ω₀, hr₀, hinv₀, hto₀, hpA₀, hhid₀, hanc₀, -⟩ :=
    fold_hide_pinsA hinjective hh hinv hend A
  /- The rest of the fold's pin pass (P-PIN steps 2–4, P-WRAP-F; `fold_pass_aux`), at the
     positions BC does not see (`toBC` unchanged): every mutable borrow pinnable for its initial
     lifetime `α₀ ∈ A`, outside the value the fold will hide, is pinned (dead; LOWER/NORM first
     when live) or wrapped below a `⊥` (live, `⊥` region). -/
  obtain ⟨Ω₁, hr₀₁, hinv₁, hto₀₁, hpA, hhid₀₁, hanc₀₁, hdone⟩ : ∃ Ω₁,
      Reorg D Δ (hideBase Γ γs) Ω₀ (hideBase Γ γs) Ω₁ ∧
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω₀.toBC ∧
      Env.DeadVisiblePinnedP A Ω₁ ∧ Ω₁.hidden = Ω₀.hidden ∧
      (∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω₀.anchors) ∧
      Ω₁.FoldPassDone (fun a => A a ∧ ¬ Ω₁.ProtAfterHide Γ γs a)
        (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
        ∃ S : PathElems, π_b = π_U ++ S) := by
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hendΩ : BC.Env.Endable D Δ.toBC Γ Ω.toBC := Env.endable_toBC_of_withSymbols hinjective
      hwf.declsWf (fun q hq => ((hwf.bindingsWf q hq).weak hwf.declsWf).toBCWF) hend
    have hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω₀.hidden := by
      rintro a (hγ | ⟨γ, -, hc⟩)
      · exact .inl hγ
      · rw [hhid₀]
        cases hc with
        | single h => exact .inr (Env.mem_hidden_of_mem_anchors h.1)
        | tail _ h => exact .inr (Env.mem_hidden_of_mem_anchors h.1)
    have hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω₀.anchors ∧ (x ∈ Ω₀.hidden ∨ x ∈ γs)) γ a := by
      simp only [hhid₀, hanc₀]
      exact fun _ ha => ha
    obtain ⟨Ω₁, ⟨h1, h2, h3, h4, h5, h6, -⟩, hdone⟩ :=
      fold_pass_aux hh A p _ _ Ω₀ rfl rfl hinv₀ (hto₀ ▸ hendΩ) hpA₀ hAh hAr
        (Env.FoldHval.of_toBC_eq hto₀ ⟨Ω_r', hwrite, hvalid⟩)
        (by rw [hto₀]; exact envAccess_toBC_of_withSymbols_w2 hinjective hacc)
    exact ⟨Ω₁, h1, h2, h3, h4, h5, h6, hdone⟩
  have hr₁ := hr₀.trans hr₀₁
  have hto₁ : Ω₁.toBC = Ω.toBC := hto₀₁.trans hto₀
  have hhid₁ : Ω₁.hidden = Ω.hidden := hhid₀₁.trans hhid₀
  have hanc₁ : ∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors := fun q => (hanc₀₁ q).trans (hanc₀ q)
  obtain ⟨Ω', σ', -, -, -, -, -, -, -, hr₂, hinv₂, hσ', -, hres, -, -⟩ :=
    reorganization_fold_hide_sim_of_pass ∅ hinjective hh hacc hfold hend hwrite hvalid hinv₁
      hto₁ hhid₁ hanc₁ hpA hdone
  exact ⟨Ω', hr₁.trans hr₂, hinv₂, σ', hσ', hres⟩

end BorrowCheck.LLBCA
