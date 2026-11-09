module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldEvidence


@[expose] public section

namespace BorrowCheck.LLBCA

/-- **(a) Policy P's pins before a hide.** Before Reorg-Fold hides `γ⃗`, every visible dead
    mutable borrow of the current frame whose initial lifetime is in `γ⃗` is pinned
    (Reorg-PinDeadMutableBorrow, premise from BC's `endable(Γ, Ω)`, dead clause `τ_c ≤ τ_p`);
    the pins keep `sim_inv` and the BC view. (`init_lfts` after the fold, (b), follows in
    `fold_hide_sim` from `Env.initLfts_avoid`.) -/
theorem fold_hide_pins {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Endable D Δ.toBC Γ (Ω.toBCWithSymbols σ)) :
    ∃ Ω₁, Reorg D Δ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ ∧
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Env.DeadVisiblePinned γs Ω₁ := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  exact fold_hide_pins_aux hh _ Ω rfl hinv
    (Env.endable_toBC_of_withSymbols hinjective hwf.declsWf
      (fun q hq => ((hwf.bindingsWf q hq).weak hwf.declsWf).toBCWF) hend)

/-- Below a written path whose old and new values have the same children, the reads before
    and after the write agree. -/
theorem EnvWrite.read_below_iff {Ω Ω' : Env} {π : Path} {old new x : Value}
    (hrπ : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hc : ∀ e, old.childAt e = new.childAt e) {S : PathElems} (hS : S ≠ []) :
    EnvRead Ω (π ++ S) x ↔ EnvRead Ω' (π ++ S) x := by
  constructor
  · intro h
    cases S with
    | nil => exact absurd rfl hS
    | cons e S =>
        cases hrπ with
        | base hl hrd =>
            cases h with
            | base hl' hrd' =>
                change Ω.lookup π.pos = _ at hl'
                rw [hl] at hl'
                cases hl'
                obtain ⟨y, hy, hyS⟩ := Read.split hrd'
                obtain rfl := Read.det hy hrd
                obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hyS
                rw [hc e] at hce
                exact hw.read_written.append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
  · intro h
    rcases EnvWrite.read_cases hw h with ⟨hd, -⟩ | ⟨S₂, hS₂, hR⟩ | ⟨S₃, hπ, hne, -⟩
    · exact absurd ⟨rfl, List.prefix_append _ _⟩ hd.1
    · have hS₂' : S = S₂ := by
        have h' : π.projs ++ S = π.projs ++ S₂ := congrArg Path.projs hS₂
        exact List.append_cancel_left h'
      subst hS₂'
      cases S with
      | nil => exact absurd rfl hS
      | cons e S =>
          obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hR
          rw [← hc e] at hce
          exact hrπ.append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
    · have h' : π.projs = π.projs ++ S ++ S₃ := congrArg Path.projs hπ
      have hl := congrArg List.length h'
      simp only [List.length_append] at hl
      cases S with
      | nil => exact absurd rfl hS
      | cons e S => simp at hl; omega

/-- A folded value does not lie strictly above a visible position. -/
theorem EnvRead.not_folded_above_visible {Ω : Env} {ρ : Path} {e : PathElem} {R : PathElems}
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Value}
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
    {Ω₁ : Env} {σ : SymbolId → SymbolId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ))
    (hdvp : Env.DeadVisiblePinned γs Ω₁)
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {θ'₀ : BC.Value} {υs : List Value} {Ω' : Env}
    (hfv : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some (αs', θ'₀)) τs' υs γs none false))
    (hrπ : EnvRead Ω₁ π (.adt T n true none τs υs [] none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some (αs', θ'₀)) τs' υs γs none false) Ω')
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) (hvisπ : Ω₁.VisiblePath π)
    (hcurπ : ¬ Ω₁.OutsideCurFrame π)
    (hviews : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∉ γs) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : EnvRead Ω' π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ Ω'.VisiblePath π_b)
    (hcond : α₀ ∈ Ω'.hidden ∨ (Ω'.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.killSet γs.toFinset).frozen))
    (hfold : α = none ∨ ¬ Ω'.InsideFoldedHidingChain π_b α₀)
    (hnew : (∃ S : PathElems, π_b = π ++ S) ∨
      (α₀ ∈ γs ∧ α₀ ∉ Ω₁.hidden ∧ ¬ Ω₁.OutsideCurFrame π_b)) :
    (α = none ∨ Ω'.InsideFoldedNotHiding π_b α₀ →
      HasType D Δ (Env.hctx (Γ.killSet γs.toFinset) Ω') ∅ w τ_p) ∧
    (α ≠ none →
      HasType D Δ ((Env.hctx (Γ.killSet γs.toFinset) Ω').kill (some α₀)) ∅ w τ_p) := by
  have hextK : (Γ.killSet γs.toFinset).extend Ω'.hidden [] =
      (hideBase Γ γs).extend Ω₁.hidden [] := hh.kill_extend hmemH
  have hWK : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω₁) (Env.hctx (Γ.killSet γs.toFinset) Ω') :=
    Env.hctx_le (by rw [hextK]; exact BC.Ctx.Le.refl _) fun _ _ h _ =>
      .inl (hw.anchors_sub hrπ (List.Subperm.refl _) _ h)
  have hEK : BC.Ctx.Le ((hideBase Γ γs).extend Ω₁.hidden []) (Env.hctx (Γ.killSet γs.toFinset) Ω') := by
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
  -- the borrow is inside the new folded value, or at a path disjoint from it, where it is
  -- read before the fold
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
  -- the borrow lies in the current frame, so its initial lifetime is hidden by the fold or
  -- was hidden before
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
  · /- TODO(selfref): the rows of `reports/bc3-fks-rows.md` not closed below. Closed:
       forgettability routes (`Env.ForgetRoute`), the new folded value, positions below a type
       variable, the dead borrows (current lifetime dead in `Γ₀ ∪ {hidden(Ω₁), ∅}`, by the endable
       evidence taken there, Q5: `mutBorrow_killSetW_of_endable`, `FoldEvidence.lean`), and the
       borrows outside the new value with `α₀ ∈ γ⃗` whose content and promise avoid `γ⃗` (the same
       evidence in `kill(Γ, γ⃗) ∪ {hidden(Ω₁), ∅}`, lifted by `γ⃗`). Remaining: (1) a live borrow
       `MB(ℓ, γ, γ, …)` with `γ ∈ γ⃗`, outside the new folded value, in the current frame, whose
       content or promise mentions one of the newly hidden `γ⃗`: the evidence lives in
       `kill(Γ, γ⃗)`, where `γ⃗` are dead, and `frozen_kill_steps` asks the killed form in
       `kill(Γ, γ⃗) ∪ {hidden(Ω'), ∅}` killed at `γ` only (the other `γ'` live and unconstrained),
       and the live form inside a folded value not hiding `γ` (false below a bottom, CE-L1 of
       `reports/bc3-fks-rows.md`; here reached outside forgettability routes); (2) forgettability
       routes through an anchored folded value (`ζ ≠ none`), under the anchor design study
       (`reports/bc3-anchor-order.md`, CE-A1). -/
    sorry
  rcases hdone with hroute | ⟨k, S, υ, rfl, hk, hSv⟩ | hvar | ⟨hdead, havoid⟩ | hdeadH |
    ⟨hdj, havoid⟩
  · -- below a bottom, in a forgettable content, or in an anonymous binding: the kill-step of
    -- Forgettable-MutableBorrow
    have hk := hroute.mutBorrow_kill hwf₁.toWellFormed hanon₁ hr₁.1
    obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue_hctx hr₁.1
    have hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω₁) α (some α₀) := hwm.1
    refine ⟨fun h => ?_, fun _ => (hk.mono (BC.Ctx.Le.kill_le hle)).mono (hWK.kill _)⟩
    rcases h with rfl | hin
    · exact hk.mono hWK
    · exact absurd (hr₁.2 hin.visiblePathUpToFolded) hroute.not_visiblePathUpToFolded
  · -- inside the new folded value: a live borrow with `α₀ ∈ γ⃗` is exempt, a dead visible
    -- one was pinned; with `α₀ ∉ γ⃗` the initial lifetime was hidden before the fold, so the
    -- borrow was subject in `Ω₁` (at a visible position it would be a hidden initial lifetime of
    -- a named binding)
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
          rcases hfold with hα | hfold
          · cases hα
          · exact hfold (Env.InsideFoldedHiding.chain ⟨π, .field k, S, T, n, some (αs', θ'₀), τs',
              υs, γs, none, false, rfl, rfl, hw.read_written, hγ⟩)
    have hh₁ : α₀ ∈ Ω₁.hidden := hαcase.resolve_left hγ
    by_cases hP : α₀ ∈ Env.prot (hideBase Γ γs) Ω₁
    · -- TODO(selfref): stage 7 (WP7c, O4a): L8 at Reorg-Fold for a borrow in the new folded value whose `α₀` was protected through `γ⃗`.
      have hO4a : (α = none ∨ Ω'.InsideFoldedNotHiding (π ++ (.field k :: S)) α₀ →
          HasType D Δ (Env.hctx (Γ.killSet γs.toFinset) Ω') ∅ w τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx (Γ.killSet γs.toFinset) Ω').kill (some α₀)) ∅ w τ_p) := by
        sorry
      exact hO4a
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
    have hf₁ : Env.FrozenKillSteps D Δ (hideBase Γ γs) Ω₁ := hinv₁.frozenKillSteps.1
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
    have hfold₁ : α = none ∨ ¬ Ω₁.InsideFoldedHidingChain (π ++ (.field k :: S)) α₀ :=
      hfold.imp_right fun h hi => h (Env.InsideFoldedHidingChain.transport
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
  · -- below a type variable: the value there is frozen, but neither a lifetime to hide nor a
    -- hidden one is frozen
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

  · -- a dead borrow whose content and promise mention no hidden lifetime: BC's endability
    -- types its content at its promise
    have hD := hwf₁.declsWf
    have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
      ((hwf₁.bindingsWf q hq).weak hD).toBCWF
    have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
    have hall₀ : BC.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun p hp =>
      BC.Value.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ p hp)
    -- TODO(selfref): stage 7 (WP7c, O4b): the endable evidence types a dead borrow's content in `Γ₀^Ω₁` (replaces `hcl`/`hfr`).
    have hk : HasType D Δ (Env.hctx (hideBase Γ γs) Ω₁) ∅ w τ_p := by sorry
    exact ⟨fun _ => hk.mono hWK, fun _ => BC.Subtype.kill_mono (some α₀) (hk.mono hWK)⟩

  · -- a borrow dead with the hidden lifetimes live: the endable evidence of its root, taken in
    -- `Γ₀ ∪ {hidden(Ω₁), ∅}` (Q5), types its content at its promise there
    have hD := hwf₁.declsWf
    have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
      ((hwf₁.bindingsWf q hq).weak hD).toBCWF
    have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
    have hall₀ : BC.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun p hp =>
      BC.Value.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ p hp)
    have hh₀ : HideCtx (hideBase Γ γs) [] :=
      ⟨by simp, by simp, fun _ _ _ => by simp⟩
    have hcurρ : π_b.pos < Ω₁.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcurb₀
      omega
    have hdead₀ : BC.LftDead ((Env.hctx (hideBase Γ γs) Ω₁).killSet
        ([] : List Lifetime).toFinset) α := by
      rw [List.toFinset_nil, BC.LftCtx.killSet_empty]
      exact BC.LftDead.hctx_iff.mpr hdeadH
    obtain ⟨⟨bp, bP⟩, hrb⟩ : ∃ π', π' = π_b := ⟨_, rfl⟩
    subst hrb
    have hk₀ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).killSet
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

  · -- a borrow disjoint from the new folded value, whose content and promise mention none of
    -- `γ⃗`: its current lifetime dies with `γ⃗`, and the endable evidence below the value where
    -- its path leaves the spine of the fold (whose BC view avoids `γ⃗`), taken in
    -- `Γ₀ ∪ {hidden(Ω₁), ∅}` (Q5), types its content in `kill(Γ, γ⃗) ∪ {hidden(Ω₁), ∅}`
    have hγ : α₀ ∈ γs := by
      rcases hnew with ⟨S, rfl⟩ | ⟨h, -, -⟩
      · exact absurd ⟨rfl, List.prefix_append _ _⟩ hdj.1
      · exact h
    have hD := hwf₁.declsWf
    have hbw : ∀ q ∈ Ω₁.bindings, q.2.toBC.WellFormed D Δ.toBC := fun q hq =>
      ((hwf₁.bindingsWf q hq).weak hD).toBCWF
    have hallΓ := Env.endable_toBC_of_withSymbols hinjective hD hbw hend₁
    have hall₀ : BC.Endable D Δ.toBC (hideBase Γ γs) Ω₁.toBC := fun p hp =>
      BC.Value.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hallΓ p hp)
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
    have hK : (Env.hctx (hideBase Γ γs) Ω₁).killSet γs.toFinset =
        Env.hctx (Γ.killSet γs.toFinset) Ω₁ := by
      rw [← hh.base_kill, ← Env.hctx_killSet_filter hXb hgroupB, Finset.filter_true_of_mem hγX]
    -- `α₀ ∈ γ⃗` is not yet hidden, and only reflexively constrained in the stored context
    have hdeadKH : BC.LftDead ((Env.hctx (hideBase Γ γs) Ω₁).killSet γs.toFinset) α := by
      have hunc := hh.base_hide.unc hγ
      rcases Env.hctx_lftLe_into_visible_unconstrained (hγX α₀ (List.mem_toFinset.mpr hγ))
          (fun c hc hne => (hunc c hc hne).2) hwm.1 with rfl | hd'
      · exact BC.LftDead.killSet_mem _ (List.mem_toFinset.mpr hγ)
      · exact BC.LftDead.killSet_mono _ hd'
    have hcurρ : π_b.pos < Ω₁.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcurb₀
      omega
    obtain ⟨Q, R, c, -, hρ, hcR, hdρ, hsrc⟩ := hr₁.1.exists_offSpine hvisπ hdj
    have hk₀ : HasType D Δ ((Env.hctx (hideBase Γ γs) Ω₁).killSet γs.toFinset) ∅ w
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
    simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff] at hbcw
    obtain ⟨-, hτw, hww, -⟩ := hbcw
    have hk' : HasType D Δ (Env.hctx (Γ.killSet γs.toFinset) Ω') ∅ w τ_p :=
      BC.Subtype.hctx_of_hidden_add hD hmemH
        (fun p hp => hw.anchors_sub hrπ (List.Subperm.refl _) _ hp)
        (fun x hx => (havoid x hx).1) (fun x hx => (havoid x hx).2) hww.toL hww.closed
        hτw.closed hk₀
    exact ⟨fun _ => hk', fun _ => BC.Subtype.kill_mono (some α₀) hk'⟩

/-- **(c) `frozen_kill_steps` after the fold**, in `kill(Γ, γ⃗)`, for an environment where the
    pins of policy P have been applied. Borrows strictly above the fold path are visible; those
    disjoint from it that were subject in `Ω₁` are transported (the context is unchanged,
    `HideCtx.kill_extend`); the others are newly subject (`fold_hide_frozenKillSteps_new`). -/
theorem fold_hide_frozenKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₁ : Env}
    {σ : SymbolId → SymbolId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ))
    (hdvp : Env.DeadVisiblePinned γs Ω₁)
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {θ'₀ : BC.Value} {υs : List Value} {Ω' : Env}
    (hfv : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some (αs', θ'₀)) τs' υs γs none false))
    (hrπ : EnvRead Ω₁ π (.adt T n true none τs υs [] none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some (αs', θ'₀)) τs' υs γs none false) Ω')
    (hcurπ : ¬ Ω₁.OutsideCurFrame π)
    (hviews : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∉ γs)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) (hvisπ : Ω₁.VisiblePath π) :
    Env.FrozenKillSteps D Δ (Γ.killSet γs.toFinset) Ω' := by
  have hextK : (Γ.killSet γs.toFinset).extend Ω'.hidden [] =
      (hideBase Γ γs).extend Ω₁.hidden [] := hh.kill_extend hmemH
  have hf : Env.FrozenKillSteps D Δ (hideBase Γ γs) Ω₁ := hinv₁.frozenKillSteps.1
  have hfrz : (Γ.killSet γs.toFinset).frozen = (hideBase Γ γs).frozen := by
    rw [hh.kill_frozen, hh.base_frozen]
  have hlen := hw.curFrame_bindings_length
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcondL, hfold⟩
  have hcond : α₀ ∈ Ω'.hidden ∨
      (Ω'.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.killSet γs.toFinset).frozen) :=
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
      · -- TODO(selfref): stage 7 (WP7c, O5): L8 for a disjoint borrow leaving protection through `γ⃗` at Reorg-Fold.
        have hO5 : (α = none ∨ Ω'.InsideFoldedNotHiding π_b α₀ →
            HasType D Δ (Env.hctx (Γ.killSet γs.toFinset) Ω') ∅ w τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx (Γ.killSet γs.toFinset) Ω').kill (some α₀)) ∅ w τ_p) := by
          sorry
        exact hO5
      have hsubL : α₀ ∈ Ω₁.hidden.toFinset \ Env.prot (hideBase Γ γs) Ω₁ ∨
          (Ω₁.OutsideCurFrame π_b ∧ α₀ ∉ (hideBase Γ γs).frozen ∪ Ω₁.hidden.toFinset) := by
        by_cases hh' : α₀ ∈ Ω₁.hidden
        · exact .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh', hP⟩)
        · rcases hsub with h | ⟨ho, hnf⟩
          · exact absurd h hh'
          · exact .inr ⟨ho, by simp [hnf, hh']⟩
      obtain ⟨hn, hs⟩ := hf π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr₀,
        fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv), hsubL,
        hfold.imp_right fun hn' hi => hn' (Env.InsideFoldedHidingChain.transport
          (Env.chain_mono (fun x hx => (hmemH x).mpr (.inl hx))
            (hw.anchors_sub hrπ (List.Subperm.refl _)) α₀)
          (fun β hiβ => hiβ.write_disjoint hw hvisπ hd) hi)⟩
      have hWK : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω₁)
          (Env.hctx (Γ.killSet γs.toFinset) Ω') :=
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
      exact fold_hide_frozenKillSteps_new hinjective hh hinv₁ hend₁ hdvp hfv hrπ hw hmemH hvisπ
        hcurπ hviews hr hnv hcond hfold (Or.inr hα₀)
  · exact fold_hide_frozenKillSteps_new hinjective hh hinv₁ hend₁ hdvp hfv hrπ hw hmemH hvisπ
      hcurπ hviews hr hnv hcond hfold (Or.inl ⟨S, hS⟩)
  · rw [hπ] at hvis'
    exact absurd ((hr.visiblePath_append S).mp hvis').1 hnv

/-- **Reorg-Fold hiding `γ⃗ ≠ []`, from the base context `Γ₀ = hideBase(Γ, γ⃗)`.** The caller
    has already moved the invariant from `Γ` to the equivalent `Γ₀` (Reorg-Equiv), whose
    killing of `γ⃗` is BC's `kill(Γ, γ⃗)` (`HideCtx.base_kill`): policy P's pins
    (`fold_hide_pins`), the transfer of BC's fold to LLBCα (`fold_transfer`), and LLBCα
    Reorg-Fold with the move of `sim_inv` to `kill(Γ, γ⃗)` (`fold_hide_sim`). -/
theorem reorganization_fold_hide_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path} {τ τ' : BC.Value}
    {γs : List Lifetime}
    (hinjective : Function.Injective σ) (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols σ) p .mut τ π)
    (hfold : BC.Fold D Δ.toBC Γ γs τ τ')
    (hend : BC.Endable D Δ.toBC Γ (Ω.toBCWithSymbols σ))
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols σ) π τ' Ω_r')
    (hvalid : BC.Env.AllValidLifetimes (Γ.killSet γs.toFinset) Ω_r') :
    ∃ Ω', Reorg D Δ (hideBase Γ γs) Ω (Γ.killSet γs.toFinset) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet γs.toFinset) [] Ω' ∧
      (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        Ω'.toBCWithSymbols σ' = Ω_r') := by
  obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hdvp⟩ := fold_hide_pins hinjective hh hinv hend
  have hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ) := by
    simpa only [Env.toBCWithSymbols, hto₁] using hend
  have hσ₁ : Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
    simp only [Env.toBCWithSymbols, hto₁]
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω₁.symbols
  have hη₁ : Ω₁.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
    (Ω₁.toBCWithSymbols_congr_of_symbols hη).trans hσ₁
  rw [← hη₁] at hacc hwrite
  obtain ⟨π_l, T, n, τs, τs', αs', υs, Ω', hpl, hm, hu, hn, hfv, hw, hυv, hτ'v, hτs', hres⟩ :=
    fold_transfer η hh hinv₁ hacc hfold hwrite hvalid
  have hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs := by
    intro x w hm' a ha hγ
    have hmem : (x, w.toBC.substSymbols η) ∈ Ω_r'.bindings := by
      rw [← hres]
      simp only [Env.toBCWithSymbols, Env.toBC, BC.Env.substSymbols, bindingsToBC]
      exact List.mem_map.mpr ⟨(x, w.toBC), List.mem_filterMap.mpr ⟨_, hm', rfl⟩, rfl⟩
    have hv := (allValidLifetimes_substSymbols _ _ _).mp (hvalid _ hmem)
    exact hh.not_live_kill hγ (BC.Value.lifetimes_allLive hv a ha)
  have hrπ : EnvRead Ω₁ π_l (.adt T n true none τs υs [] none false) := by
    cases hpl with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  have hcurπ : ¬ Ω₁.OutsideCurFrame π_l := by
    have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hpos := hpl.findVarPos_of_closed (hcons ▸ hinv₁.closedCycles)
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hpos
    unfold Env.OutsideCurFrame
    omega
  have hfks := fold_hide_frozenKillSteps hinjective hh hinv₁ hend₁ hdvp hfv hrπ hw hcurπ hviews
  obtain ⟨hr₂, hinv₂⟩ := fold_hide_sim hh hinv₁ hpl hm hu hn hfv hw hυv hτ'v hτs' hviews hdvp
    hfks
  exact ⟨Ω', hr₁.trans hr₂, hinv₂, η, η.injective, hres⟩

end BorrowCheck.LLBCA
