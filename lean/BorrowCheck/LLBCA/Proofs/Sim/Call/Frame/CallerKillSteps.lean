module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementPinned
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# Kill-steps of the frames below a caller

`frozen_kill_steps` mentions the frozen set of the context. A mutable borrow in a frame below
the caller, at a position BC does not see, whose initial lifetime is live but not frozen for
the caller, keeps its kill-step in the caller's invariant; inside a callee that lifetime is
frozen, so the callee's invariant drops the obligation. `Env.CallerKillSteps` states it for a
fixed reference context (the caller's), so that it can be carried across the call and given
back to the caller's invariant after the return. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: the kill-steps, typed in `Γ ∪ {X, ∅}`, of the mutable borrows of `Ω` outside its
    current frame, at a position BC does not see, whose initial lifetime is in `F` and not frozen
    in `Γ` (the clause of `frozen_kill_steps` for the borrows outside the current frame, with the
    reference context `Γ` and hidden set `X` fixed). -/
def Env.CallerKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (F : Finset Lifetime)
    (X : List Lifetime) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) → HasType D Δ (Γ.extend X []) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).kill (some α₀)) ∅ w τ_p)

/-- Fewer hidden lifetimes in the typing context: they become dead. -/
theorem Env.CallerKillSteps.mono_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X Y : List Lifetime} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F X Ω) (hXY : ∀ a ∈ Y, a ∈ X) :
    Env.CallerKillSteps D Δ Γ F Y Ω := by
  have hle := BC.Ctx.Le.extend_nil_subset Γ hXY
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  exact ⟨fun hc => HasType.mono hle (h₁ hc), fun hα => HasType.mono (hle.kill (some α₀)) (h₂ hα)⟩

theorem Env.CallerKillSteps.mono_set {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F G : Finset Lifetime} {X : List Lifetime} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F X Ω) (hGF : G ⊆ F) :
    Env.CallerKillSteps D Δ Γ G X Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hG =>
    h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout (hGF hG)

/-- `frozen_kill_steps` gives the kill-steps outside the current frame, in the context's own
    frozen set. -/
theorem Env.SimInvariant.callerKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) (F : Finset Lifetime) :
    Env.CallerKillSteps D Δ Γ F (Env.consAnonList held Ω).hidden (Env.consAnonList held Ω) :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout _ hfr hfold =>
    h.frozenKillSteps.1 π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, .inr ⟨hout, hfr⟩, hfold⟩

/-! ### Shifting positions -/

section Shift

variable {Ω₁ Ω₂ : Env} {k c : Nat}
  (hb : ∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?)
include hb

private theorem shift_envRead {π : Path} (hπ : c ≤ π.pos) {v : Value} :
    EnvRead Ω₁ ⟨k + π.pos, π.projs⟩ v ↔ EnvRead Ω₂ π v := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, hr⟩
    simpa only [Env.lookup, hb π.pos hπ] using hl
  · rintro ⟨hl, hr⟩
    refine ⟨?_, hr⟩
    simpa only [Env.lookup, hb π.pos hπ] using hl

private theorem shift_visiblePath {π : Path} (hπ : c ≤ π.pos) :
    Ω₁.VisiblePath ⟨k + π.pos, π.projs⟩ ↔ Ω₂.VisiblePath π := by
  simp only [Env.VisiblePath, hb π.pos hπ]

private theorem shift_visiblePathUpToFolded {π : Path} (hπ : c ≤ π.pos) :
    Ω₁.VisiblePathUpToFolded ⟨k + π.pos, π.projs⟩ ↔ Ω₂.VisiblePathUpToFolded π := by
  simp only [Env.VisiblePathUpToFolded, hb π.pos hπ]

private theorem shift_insideFoldedHiding {π : Path} (hπ : c ≤ π.pos) {α₀ : Lifetime} :
    Ω₁.InsideFoldedHiding ⟨k + π.pos, π.projs⟩ α₀ ↔ Ω₂.InsideFoldedHiding π α₀ := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
    have hf : π_f = ⟨k + π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr
    refine ⟨⟨π.pos, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs, ?_, hη⟩
    exact (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hr
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
    have hf : π_f = ⟨π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr
    exact ⟨⟨k + π.pos, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs,
      (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hr, hη⟩

private theorem shift_insideFoldedNotHiding {π : Path} (hπ : c ≤ π.pos) {α₀ : Lifetime} :
    Ω₁.InsideFoldedNotHiding ⟨k + π.pos, π.projs⟩ α₀ ↔ Ω₂.InsideFoldedNotHiding π α₀ := by
  constructor
  · rintro ⟨π_f, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hη, hυ, hS⟩
    have hf : π_f = ⟨k + π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr hvis
    exact ⟨⟨π.pos, π_f.projs⟩, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hprojs,
      (shift_visiblePathUpToFolded hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hvis,
      (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hr, hη, hυ, hS⟩
  · rintro ⟨π_f, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hη, hυ, hS⟩
    have hf : π_f = ⟨π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr hvis
    exact ⟨⟨k + π.pos, π_f.projs⟩, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hprojs,
      (shift_visiblePathUpToFolded hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hvis,
      (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hr, hη, hυ, hS⟩

/-- **The kill-steps outside the current frame only depend on the bindings there**: they
    transport along a shift of the positions by `k` from the end of the current frame on. -/
theorem Env.CallerKillSteps.shift_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime}
    (hc₂ : Ω₂.curFrame.bindings.length = c)
    (hc₁ : Ω₁.curFrame.bindings.length = k + c) :
    Env.CallerKillSteps D Δ Γ F X Ω₁ ↔ Env.CallerKillSteps D Δ Γ F X Ω₂ := by
  constructor
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    have hπ : c ≤ π_b.pos := hc₂ ▸ hout
    obtain ⟨h₁, h₂⟩ := h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
      ((shift_envRead hb hπ).mpr hr) (fun hv => hnv ((shift_visiblePath hb hπ).mp hv))
      (by unfold Env.OutsideCurFrame; rw [hc₁]; simp only; omega) hF hfr
      (hfold.imp id fun hn hi => hn ((shift_insideFoldedHiding hb hπ).mp hi))
    exact ⟨fun hc => h₁ (hc.imp id (shift_insideFoldedNotHiding hb hπ).mpr), h₂⟩
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    have hge : k + c ≤ π_b.pos := hc₁ ▸ hout
    have hπ' : c ≤ (⟨π_b.pos - k, π_b.projs⟩ : Path).pos := by simp only; omega
    have he : π_b = ⟨k + (π_b.pos - k), π_b.projs⟩ := by
      cases π_b
      simp only at hge ⊢
      congr 1
      omega
    rw [he] at hr hnv hfold ⊢
    obtain ⟨h₁, h₂⟩ := h ⟨π_b.pos - k, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
      ((shift_envRead hb hπ').mp hr) (fun hv => hnv ((shift_visiblePath hb hπ').mpr hv))
      (by unfold Env.OutsideCurFrame; rw [hc₂]; exact hπ') hF hfr
      (hfold.imp id fun hn hi => hn ((shift_insideFoldedHiding hb hπ').mpr hi))
    exact ⟨fun hc => h₁ (hc.imp id (shift_insideFoldedNotHiding hb hπ').mp), h₂⟩

end Shift

/-! ### Across the pop of a frame -/

theorem Env.popFrame_bindings_split (Ω : Env) :
    Ω.popFrame.bindings =
      Ω.curFrame.bindings.map (fun p => (BC.Binder.anon, p.2)) ++ Ω.outFrames.bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change (BC.Binder.anon, v) :: (Env.mk es).popFrame.bindings =
                (BC.Binder.anon, v) ::
                  ((Env.mk es).curFrame.bindings.map (fun p => (BC.Binder.anon, p.2)) ++
                    (Env.mk es).outFrames.bindings)
              rw [ih]

theorem Env.popFrame_curFrame_length (Ω : Env) :
    Ω.popFrame.curFrame.bindings.length =
      Ω.curFrame.bindings.length + Ω.outFrames.curFrame.bindings.length := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => simp [Env.popFrame, Env.popFrameElems, Env.curFrame, Env.outFrames,
              Env.bindings]
          | binding b v =>
              change ((Env.mk es).popFrame.curFrame.bindings.length + 1) =
                ((Env.mk es).curFrame.bindings.length + 1) +
                  (Env.mk es).outFrames.curFrame.bindings.length
              omega

theorem Env.consAnonList_curFrame_length (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).curFrame.bindings.length =
      held.length + Ω.curFrame.bindings.length := by
  induction held with
  | nil => simp
  | cons v vs ih =>
      simp only [Env.consAnonList]
      rw [Env.curFrame_consAnon]
      simp only [Env.consAnon, Env.bindings_cons_binding, List.length_cons, ih]
      omega

/-- **The kill-steps of the frames below the caller after the pop**: those of the outer frames of
    the callee, at the positions shifted by the held values and the callee's frame. -/
theorem Env.CallerKillSteps.popFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {held : List Value} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F X Ω.outFrames) :
    Env.CallerKillSteps D Δ Γ F X (Env.consAnonList held Ω.popFrame) := by
  refine (Env.CallerKillSteps.shift_iff (k := held.length + Ω.curFrame.bindings.length)
    (c := Ω.outFrames.curFrame.bindings.length) ?_ rfl ?_).mpr h
  · intro i _
    rw [Env.bindings_consAnonList, Env.popFrame_bindings_split, ← List.append_assoc,
      List.getElem?_append_right (by simp)]
    simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left]
  · rw [Env.consAnonList_curFrame_length, Env.popFrame_curFrame_length]
    omega

/-! ### At the entry of a call -/

/-- **The kill-steps of the frames below the caller at the call**: those the caller's
    `frozen_kill_steps` gives outside its current frame, behind its held values. -/
theorem Env.SimInvariant.callerKillSteps_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) (F : Finset Lifetime) :
    Env.CallerKillSteps D Δ Γ F (Env.consAnonList held Ω).hidden Ω := by
  refine (Env.CallerKillSteps.shift_iff (k := held.length) (c := Ω.curFrame.bindings.length)
    ?_ rfl (Env.consAnonList_curFrame_length held Ω)).mp
    (Env.SimInvariant.callerKillSteps h F)
  intro i _
  rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]

private theorem envSubtypeAux_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (Λ : Finset LoanId) (el el' : List EnvElem), EnvSubtypeAux D Δ Γ Λ el el' →
      (Env.mk el').hidden = (Env.mk el).hidden
  | _, [], [], _ => rfl
  | Λ, .binding b v :: el, .binding b' v' :: el', h => by
      obtain ⟨-, hs, ht⟩ := h
      have ih := envSubtypeAux_hidden _ el el' ht
      simp only [Env.hidden, Env.bindings_cons_binding, List.flatMap_cons] at ih ⊢
      rw [hs.hidden_eq, ih]
  | Λ, .frame :: el, .frame :: el', h => by
      have ih := envSubtypeAux_hidden Λ el el' h
      simpa [Env.hidden, Env.bindings] using ih
  | _, [], _ :: _, h => h.elim
  | _, e :: _, [], h => by
      cases e with
      | binding => exact h.elim
      | frame => exact h.elim
  | _, .binding _ _ :: _, .frame :: _, h => h.elim
  | _, .frame :: _, .binding _ _ :: _, h => h.elim

/-- Environment subtyping keeps the hidden lifetimes. -/
theorem EnvSubtype.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') : Ω'.hidden = Ω.hidden :=
  envSubtypeAux_hidden _ Ω.elems Ω'.elems h

/-- The hidden lifetimes of a callee's entry frame are those of its arguments. -/
theorem FunDecl.envCall_hidden_mem {f_d : BC.FunDecl} {σ : BC.Subst} {υs : Nat → Value}
    {a : Lifetime} (ha : a ∈ (FunDecl.envCall f_d σ υs).hidden) :
    ∃ k < f_d.inputs.length, a ∈ (υs k).hidden := by
  simp only [Env.hidden, List.mem_flatMap] at ha
  obtain ⟨⟨b, v⟩, hp, hav⟩ := ha
  simp only [FunDecl.envCall, Env.bindings, List.filterMap_append, List.mem_append,
    List.filterMap_reverse, List.mem_reverse, List.filterMap_map, List.mem_filterMap,
    List.filterMap_cons, List.filterMap_nil, List.mem_singleton, Function.comp_apply] at hp
  rcases hp with (⟨q, -, hq⟩ | ⟨q, hq, he⟩) | he
  · simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨-, rfl⟩ := hq
    simp [Value.hidden] at hav
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    exact ⟨q.2, List.snd_lt_of_mem_zipIdx hq, hav⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    simp [Value.hidden] at hav

/-- The hidden lifetimes of a callee's entry environment are those of the caller's environment
    and held arguments. -/
theorem entry_hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {values : Nat → Value} {Ω Ω_e : Env}
    (hs : EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e) :
    ∀ a ∈ Ω_e.hidden,
      a ∈ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden := by
  intro a ha
  rw [EnvSubtype.hidden_eq hs] at ha
  simp only [Env.pushCallFrame, Env.hidden, Env.bindings, List.filterMap_append,
    List.filterMap_cons, List.flatMap_append, List.mem_append] at ha
  simp only [Env.hidden, Env.bindings_consAnonList, List.flatMap_append, List.mem_append]
  rcases ha with ha | ha
  · obtain ⟨k, hk, hak⟩ := FunDecl.envCall_hidden_mem (f_d := f_d) (σ := σ) (υs := values)
      (by simpa only [Env.hidden, Env.bindings] using ha)
    left
    simp only [List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨(.anon, values k), ⟨values k, ⟨k, hk, rfl⟩, rfl⟩, hak⟩
  · right
    simpa only [Env.bindings] using ha

/-- The kill-steps outside the current frame only depend on its length and the next frames. -/
theorem Env.CallerKillSteps.of_afterCurFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω₁ Ω₂ : Env}
    (hl : Ω₁.curFrame.bindings.length = Ω₂.curFrame.bindings.length)
    (ha : Ω₁.afterCurFrame = Ω₂.afterCurFrame) (h : Env.CallerKillSteps D Δ Γ F X Ω₂) :
    Env.CallerKillSteps D Δ Γ F X Ω₁ := by
  refine (Env.CallerKillSteps.shift_iff (k := 0) (c := Ω₂.curFrame.bindings.length) ?_ rfl
    (by rw [hl]; omega)).mpr h
  intro i hi
  rw [Nat.zero_add, Env.bindings_eq_curFrame_append, Env.bindings_eq_curFrame_append Ω₂, ha,
    List.getElem?_append_right (by omega), List.getElem?_append_right hi, hl]

/-! ### Steps of a callee -/

/-- A step keeping the outer frames and not adding hidden lifetimes keeps the kill-steps. -/
theorem Env.CallerKillSteps.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.CallerKillSteps D Δ Γ F Ω.hidden Ω.outFrames) (hout : Ω'.outFrames = Ω.outFrames)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) :
    Env.CallerKillSteps D Δ Γ F Ω'.hidden Ω'.outFrames := by
  rw [hout]
  exact h.mono_hidden hhid

/-- **Renamings.** An injective renaming of the lifetimes fixing the reference context and the
    initial lifetimes in `F` (the normalization of a reveal, Reorg-SubstLifetimes along a
    permutation) keeps the kill-steps: the typing follows the renaming. -/
theorem Env.CallerKillSteps.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinj : Function.Injective σ) (hfix : ∀ a ∈ F, σ a = a)
    (hΓ : Γ.substLifetimes σ = Γ) (h : Env.CallerKillSteps D Δ Γ F X Ω) :
    Env.CallerKillSteps D Δ Γ F (X.map σ) (Ω.substLifetimes σ) := by
  have hcΓ : LftSubstCompat σ Γ := LftSubstCompat.of_injective hinj
  have hsep : LftSubstSep σ X := fun η _ y he => hinj he
  have hc : LftSubstCompat σ (Γ.extend X []) := LftSubstCompat.of_injective hinj
  have hctx : BC.LftCtx.substLifetimesTight σ (Γ.extend X []) = Γ.extend (X.map σ) [] := by
    have := LftSubstCompat.tight_extend_sep (hc := hcΓ) (ηs := X) (C := [])
      (fun c hc => absurd hc (List.not_mem_nil)) hsep
    rw [show hc = LftSubstCompat.extend_sep (hc := hcΓ) (fun c hc => absurd hc List.not_mem_nil)
      hsep from rfl, this, hcΓ.tight_eq, hΓ]
    rfl
  have hty : ∀ {Γ₀ : BC.LftCtx} [LftSubstCompat σ Γ₀] {v : Value} {τ : BC.Value},
      HasType D Δ Γ₀ ∅ v τ →
      HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ₀) ∅ (v.substLifetimes σ)
        (τ.substLifetimes σ) := by
    intro Γ₀ _ v τ ht
    simpa using HasType.substLifetimes σ ht
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
  obtain ⟨α₀', α', p0, p, w', rfl, hα₀, rfl, rfl, rfl, rfl⟩ :=
    Value.substLifetimes_eq_mutBorrow hv
  have he : α₀' = α₀ := hinj (hα₀.trans (hfix α₀ hF).symm)
  subst he
  have hfold₀ : α' = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀' := by
    refine hfold.imp (fun hα => ?_) (fun hn hi => hn ?_)
    · cases α' with
      | none => rfl
      | some a => simp at hα
    · obtain ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hrQ, hη⟩ := hi
      have hrQ' := EnvRead.substLifetimes σ hrQ
      simp only [Value.substLifetimes] at hrQ'
      refine ⟨ρ, e, S, T, n, _, _, _, ηs.map σ, _, φ, hpos, hP, hrQ', ?_⟩
      rw [← hα₀]
      exact List.mem_map_of_mem hη
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀' α' p0 p w' hr₀
    (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis))
    ((Env.outsideCurFrame_substLifetimes σ Ω π_b).mp hout) hF hfr hfold₀
  have hnh : (Ω.substLifetimes σ).InsideFoldedNotHiding π_b α₀' →
      Ω.InsideFoldedNotHiding π_b α₀' := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hxe⟩ := EnvRead.substLifetimes_inv σ hrQ
    have hxe' := hxe
    obtain ⟨αs?', τs', ws₀, ηs₀, ζ₀, rfl, hws⟩ := Value.substLifetimes_eq_adt hxe
    simp only [Value.substLifetimes, Value.adt.injEq] at hxe'
    obtain ⟨-, -, -, -, -, -, hηe, -, -⟩ := hxe'
    subst hws
    rw [List.getElem?_map] at hυ
    obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυ
    refine ⟨ρ, k, S, T, n, αs?', τs', ws₀, ηs₀, ζ₀, φ, υ₀, hpos, hQ,
      (Env.visiblePathUpToFolded_substLifetimes σ Ω ρ).mp hvf, hx, fun hm => hη ?_,
      hυ₀, (Value.visibleAlong_substLifetimes σ υ₀ S).mp hvυ⟩
    rw [← hηe, ← hα₀]
    exact List.mem_map_of_mem hm
  refine ⟨fun hα => ?_, fun hα => ?_⟩
  · have hα' : α' = none ∨ Ω.InsideFoldedNotHiding π_b α₀' := by
      refine hα.imp (fun h0 => ?_) hnh
      cases α' with
      | none => rfl
      | some a => simp at h0
    have h' := hty (Γ₀ := Γ.extend X []) (hn hα')
    rwa [hctx] at h'
  · have hα' : α' ≠ none := by
      intro h0
      subst h0
      exact hα rfl
    have h' := hty (Γ₀ := (Γ.extend X []).kill (some α₀')) (hs hα')
    rw [BC.LftCtx.substLifetimesTight_kill σ, hctx, Option.map_some, hα₀] at h'
    exact h'

/-- **Transport** along a correspondence of the borrows outside the current frame keeping their
    initial lifetime, promise and the BC view of their content. -/
theorem Env.CallerKillSteps.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π ∧
        (Ω.InsideFoldedHiding π α₀ → Ω'.InsideFoldedHiding π' α₀) ∧
        (Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π α₀))
    (h : Env.CallerKillSteps D Δ Γ F X Ω) : Env.CallerKillSteps D Δ Γ F X Ω' := by
  have hty : ∀ {Γ₀ : BC.LftCtx} {v v₀ : Value} {τ : BC.Value}, v.toBC = v₀.toBC →
      HasType D Δ Γ₀ ∅ v₀ τ → HasType D Δ Γ₀ ∅ v τ := by
    intro Γ₀ v v₀ τ he ht
    unfold HasType at ht ⊢
    rw [he]
    exact ht
  intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨π, w₀, hr₀, he, hnv₀, hout₀, hins, hnh⟩ := hmb hr hnv hout
  obtain ⟨h₁, h₂⟩ := h π ℓ α₀ α τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hF hfr
    (hfold.imp_right fun hn hi => hn (hins hi))
  exact ⟨fun hc => hty he (h₁ (hc.imp_right hnh)), fun hα => hty he (h₂ hα)⟩

private theorem path_not_strict_extends_of_prefix {q π : Path} {S : PathElems}
    (hπ : π = q ++ S) (hne : S ≠ []) : ∀ (e : PathElem) (S' : PathElems), q ≠ π ++ (e :: S') := by
  intro e S' he
  have h1 : q.projs = π.projs ++ e :: S' := congrArg Path.projs he
  have h2 : π.projs = q.projs ++ S := congrArg Path.projs hπ
  have h3 := congrArg List.length h1
  rw [h2, List.length_append, List.length_append, List.length_cons] at h3
  have : S.length ≠ 0 := by simpa using hne
  omega

private theorem path_append_cons_eq (q : Path) (e : PathElem) (S : PathElems) :
    q ++ (e :: S) = q ++ [e] ++ S := by
  obtain ⟨p, P⟩ := q
  show (⟨p, P ++ e :: S⟩ : Path) = ⟨p, (P ++ [e]) ++ S⟩
  simp

/-- **Wraps in place** (the hidden shared loans of `Rv-SharedBorrow-Borrow` and
    `Rv-SharedBorrow-Loan`, in any frame): replacing the value read at a path by a value holding
    it as its only, visible child keeps the kill-steps, provided the path is visible or the
    wrapper keeps the BC view (a hidden shared loan). -/
theorem Env.CallerKillSteps.wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env} {π : Path} {v_a nv : Value}
    {e₀ : PathElem}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hcase : Ω.VisiblePath π ∨ nv.toBC = v_a.toBC)
    (h : Env.CallerKillSteps D Δ Γ F X Ω) : Env.CallerKillSteps D Δ Γ F X Ω' := by
  have hlen := hw.curFrame_bindings_length
  have hvisπ : Ω.VisiblePath π → Ω'.VisiblePath π := (hw.visiblePath_iff π
    (fun e S he => by
      have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
      simp at h')).mpr
  have hnvread : ∀ {S : PathElems} {r : Value}, Read nv S r →
      r = nv ∨ ∃ S', S = e₀ :: S' ∧ Read v_a S' r := by
    intro S r hS
    cases S with
    | nil => exact Or.inl (Read.det hS (.base rfl rfl))
    | cons e S' =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        obtain ⟨rfl, rfl⟩ := (hchild e c).mp hc
        exact Or.inr ⟨S', rfl, hcS⟩
  have habove : ∀ {q : Path} {S : PathElems} {old r : Value}, π = q ++ S →
      EnvRead Ω q old → Write old S nv r → nv.toBC = v_a.toBC → r.toBC = old.toBC := by
    intro q S old r hπ hq hW hbc
    have hr' : EnvRead Ω ⟨q.pos, q.projs ++ S⟩ v_a := by
      rw [hπ] at hr
      exact hr
    obtain ⟨m, hm, hmS⟩ := EnvRead.split hr'
    have he : m = old := EnvRead.det hm hq
    subst he
    exact hW.toBC_congr hmS hbc
  refine Env.CallerKillSteps.transport ?_ h
  intro q ℓ α₀ α τ_p_0 τ_p w hq hnv hout
  have hout' : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rw [← hlen]
    exact hout
  rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    exact ⟨q, w, hr₀, rfl, fun hv => hnv ((hw.visiblePath_iff q hqext).mpr hv), hout',
      (hw.insideFoldedHiding_iff q hqext).mpr, (hw.insideFoldedNotHiding_iff q hqext).mp⟩
  · rcases hnvread hS with he | ⟨S', rfl, hS'⟩
    · exact absurd he hnmb
    · have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
        intro e S he
        have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
        simp at h'
      have hnvr : EnvRead Ω' π nv := EnvWrite.read_written hw
      obtain ⟨πp, πP⟩ := π
      refine ⟨⟨πp, πP ++ S'⟩, w, hr.append hS', rfl, fun hv => hnv ?_, ?_, fun hi => ?_,
        fun hi => Env.InsideFoldedNotHiding.unwrap hr hw hchild hvchild hi⟩
      · have hv' := ((hr.visiblePath_append S').mp hv)
        refine (hw.visiblePath_append (e₀ :: S')).mpr ⟨hv'.1, ?_⟩
        exact Value.visibleAlong_cons.mpr ⟨v_a, hvchild, hv'.2⟩
      · exact hout'
      · rcases Env.InsideFoldedHiding.append_cases (T := S') hr hi with
          hi | ⟨a, e, S, r, hS', hra, hf⟩
        · exact ((hw.insideFoldedHiding_iff _ hπself).mpr hi).append (e₀ :: S')
        · subst hS'
          have hnva : Read nv (e₀ :: a) r :=
            Read.cons_iff.mpr ⟨v_a, (hchild _ _).mpr ⟨rfl, rfl⟩, hra⟩
          exact Env.InsideFoldedHiding.of_read (a := e₀ :: a) hnvr hnva hf
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S'' =>
        obtain ⟨w₀, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
        rcases hcase with hvis | hbc
        · exfalso
          have hv' := hvisπ hvis
          rw [hπ] at hv'
          exact hnv ((hq.visiblePath_append _).mp hv').1
        · have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
            rw [hπ, path_append_cons_eq]
          have hq' : EnvRead Ω (q ++ [PathElem.deref]) w₀ :=
            hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
          have hne' := path_not_strict_extends_of_prefix hπ hne
          exact ⟨q, w₀, hold, habove hπ' hq' hW' hbc,
            fun hv => hnv ((hw.visiblePath_iff q hne').mpr hv), hout',
            (hw.insideFoldedHiding_iff q hne').mpr, (hw.insideFoldedNotHiding_iff q hne').mp⟩

/-- **Up to the sets of the cyclic values** (`Reorg-EnlargeCyclicSets`): the kill-steps are kept. -/
theorem Env.CallerKillSteps.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    (h : Env.CallerKillSteps D Δ Γ F X Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.CallerKillSteps D Δ Γ F X Ω' := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀ := by
    refine hfold.imp_right fun hn hi => hn (Env.InsideFoldedHiding.of_prefixReads'
      (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
        exact ⟨Q, e, S, τs, υs', hP, hx⟩
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀ α τ_p_0 τ_p u hv
    (fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis))
    ((heq.outsideCurFrame_iff π_b).mpr hout) hF hfr hfold₀
  have hnh : Ω'.InsideFoldedNotHiding π_b α₀ → Ω.InsideFoldedNotHiding π_b α₀ := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq.symm
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := hex
        rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
        have hk := congrArg (fun l => l[k]?) hυs
        simp only [List.getElem?_map, hυ, Option.map_some] at hk
        obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk.symm
        refine ⟨ρ, k, S, T, n, αs, τs, υs', ηs, ζ, φ, υ', hpos, hQ,
          (heq.visiblePathUpToFolded_iff ρ).mpr hvf, hx, hη, hυ', ?_⟩
        rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
        exact hvυ
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  exact ⟨fun hα => (hn (hα.imp_right hnh)).of_eraseCyclicSets hu.symm,
    fun hα => (hs hα).of_eraseCyclicSets hu.symm⟩

theorem Env.eraseCyclicSets_outFrames (Ω : Env) :
    Ω.eraseCyclicSets.outFrames = Ω.outFrames.eraseCyclicSets := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem Env.CyclicSetsEq.outFrames {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
  unfold Env.CyclicSetsEq at h ⊢
  rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, h]

/-- `Reorg-EnlargeCyclicSets` keeps the kill-steps of the outer frames. -/
theorem Env.CallerKillSteps.enlargeCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    (h : Env.CallerKillSteps D Δ Γ F X Ω.outFrames) (he : EnlargeCyclicSets Γ' Ω Ω') :
    Env.CallerKillSteps D Δ Γ F X Ω'.outFrames :=
  h.of_cyclicSetsEq (Env.CyclicSetsEq.outFrames he.cyclicSetsEq)

/-- **Symbolic expansion** (`Eval-Switch-Symbolic`, `Env.expandFn` on the whole environment):
    the kill-steps are kept, the typings following the expansion (`HasType.expandFn`) when every
    conditional guarded by `s` selects `c` and the environment is well formed. -/
theorem Env.CallerKillSteps.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω : Env} (hD : D.WellFormed) {s : SymbolId}
    {c : Bool} (hg : Ω.GuardsAgree s c)
    {Γw : BC.LftCtx} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γw Ω allowDead)
    (h : Env.CallerKillSteps D Δ Γ F X Ω) :
    Env.CallerKillSteps D Δ Γ F X (Ω.expandFn s c) := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.outsideCurFrame_expandFn] at hout
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π' α₀ := by
    refine hfold.imp_right fun hn hi => hn (Env.InsideFoldedHiding.of_prefixReads'
      (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
    have htr := Env.trPath_append (s := s) hrQ (e :: S)
    have hπ' : π' = (⟨π'.pos, Q⟩ : Path) ++ (e :: S) := by
      obtain ⟨k, P⟩ := π'
      change P = Q ++ e :: S at hP
      subst hP
      rfl
    rw [← hπ'] at htr
    have hne : ∀ b w τ_i_0 τ, Value.adt T n false αs τs υs ηs ζ φ ≠ .ifThenElse s b w τ_i_0 τ :=
      fun _ _ _ _ h => by cases h
    have hcons : ∃ R, Value.trProjs s (.adt T n false αs τs υs ηs ζ φ) (e :: S) = e :: R := by
      cases hc : (Value.adt T n false αs τs υs ηs ζ φ).childAt e with
      | none =>
          refine ⟨S, ?_⟩
          simp only [Value.trProjs, hc, Value.isGuard_false hne, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
      | some w => exact ⟨_, Value.trProjs_cons_of_ne hne hc⟩
    obtain ⟨R, hR⟩ := hcons
    refine ⟨(Env.trPath s Ω ⟨π'.pos, Q⟩).projs, e, R, τs.map (BC.Value.expandFn s c),
      υs.map (Value.expandFn s c), ?_, ?_⟩
    · rw [htr, hR]
      rfl
    · have h₁ := EnvRead.expandFn (s := s) (c := c) hrQ
      simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte] at h₁
      exact h₁
  have hnh : (Ω.expandFn s c).InsideFoldedNotHiding (Env.trPath s Ω π') α₀ →
      Ω.InsideFoldedNotHiding π' α₀ := by
    rintro ⟨ρ, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, ⟨x, u, hu, hvu⟩, hrQ, hη, hυ,
      hvυ⟩
    cases hry with
    | @base root hl hread =>
        obtain ⟨ρp, Q'⟩ := ρ
        change ρp = π'.pos at hpos
        subst hpos
        have htr : Value.trProjs s root π'.projs = Q' ++ .field k :: S' := by
          have h₀ : (Env.trPath s Ω π').projs = Value.trProjs s root π'.projs := by
            simp only [Env.trPath, hl]
          rw [← h₀]
          exact hQ
        cases hrQ with
        | @base root' hl' hread' =>
            change (Ω.expandFn s c).lookup π'.pos = some root' at hl'
            rw [Env.lookup_expand, hl, Option.map_some, Option.some.injEq] at hl'
            subst hl'
            obtain ⟨b, r, hbr, hlr⟩ : ∃ b r, Ω.bindings[π'.pos]? = some (b, r) ∧ r = root := by
              unfold Env.lookup at hl
              obtain ⟨⟨b, r⟩, hbr, hlr⟩ := Option.map_eq_some_iff.mp hl
              exact ⟨b, r, hbr, hlr⟩
            subst hlr
            change (Ω.expandFn s c).bindings[π'.pos]? = _ at hu
            rw [Env.expand_bindings, List.getElem?_map, hbr, Option.map_some,
              Option.some.injEq, Prod.mk.injEq] at hu
            obtain ⟨rfl, rfl⟩ := hu
            obtain ⟨Q, S, αs₀, τs₀, υs₀, υ₀, hP, hQr, hυ₀, hv₀, hvQ⟩ :=
              Value.foldedNotHiding_of_expandFn hread htr hread' hυ hvυ hvu
            exact ⟨⟨π'.pos, Q⟩, k, S, T, n, αs₀, τs₀, υs₀, ηs, ζ, φ, υ₀, rfl, hP,
              ⟨x, r, hbr, hvQ⟩, .base hl hQr, hη, hυ₀, hv₀⟩
  obtain ⟨hn, hs⟩ := h π' ℓ α₀ α τ_p₀_0 τ_p₀ v₀ hry
    (fun hv => hnv (Env.VisiblePath.expandFn hry hv)) hout hF hfr hfold₀
  obtain ⟨p', P'⟩ := π'
  obtain ⟨_, hwb⟩ := hwf.wellFormed_read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  have hwv : v₀.WeakWellFormed D Δ := hwb.weak hD
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  exact ⟨fun hα => HasType.expandFn hD s c hwv hgv (hn (hα.imp_right hnh)),
    fun hα => HasType.expandFn hD s c hwv hgv (hs hα)⟩

/-- **Pointwise binding changes** (`Env.InitialViews`, …): every binding is replaced by a related
    value with the same binder, frames kept. The kill-steps are kept when the relation keeps the
    visible positions and the folded values hiding a lifetime, and gives back the mutable borrows
    (with the BC views of their contents) and the folded values not hiding a lifetime. -/
theorem Env.CallerKillSteps.pointwise {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env} {R : Value → Value → Prop}
    (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧ R p.2 q.2)
      Ω.bindings[i]? Ω'.bindings[i]?)
    (hvis : ∀ {v v' : Value} {P : PathElems}, R v v' → v.VisibleAlong P → v'.VisibleAlong P)
    (hmb : ∀ {v v' : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {c' : Value}, R v v' →
      Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') →
      ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧ c'.toBC = c.toBC)
    (hadt : ∀ {v v' : Value} {P : PathElems} {T : String} {n : Nat}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {cs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}, R v v' →
      Read v P (.adt T n false αs τs cs ηs ζ φ) → ηs ≠ [] →
      ∃ (T' : String) (n' : Nat) (αs' : Option (List (Option Lifetime))) (τs' : List BC.Value)
        (cs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        Read v' P (.adt T' n' false αs' τs' cs' ηs ζ' φ'))
    (hadtb : ∀ {v v' : Value} {Q : PathElems} {k : Nat} {S : PathElems} {T : String} {n : Nat}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {υ : Value} {α₀ : Lifetime}, R v v' →
      Read v' Q (.adt T n false αs τs υs ηs ζ φ) → v'.VisibleAlongUpToFolded Q → α₀ ∉ ηs →
      υs[k]? = some υ → υ.VisibleAlong S →
      ∃ (Q' : PathElems) (k' : Nat) (S' : PathElems) (T' : String) (n' : Nat)
        (αs' : Option (List (Option Lifetime))) (τs' : List BC.Value)
        (υs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime) (φ' : Bool)
        (υ' : Value),
        Q ++ .field k :: S = Q' ++ .field k' :: S' ∧
        Read v Q' (.adt T' n' false αs' τs' υs' ηs' ζ' φ') ∧ v.VisibleAlongUpToFolded Q' ∧
          α₀ ∉ ηs' ∧ υs'[k']? = some υ' ∧ υ'.VisibleAlong S')
    (h : Env.CallerKillSteps D Δ Γ F X Ω) : Env.CallerKillSteps D Δ Γ F X Ω' := by
  have hpair : ∀ {i : Nat} {q : Binder × Value}, Ω'.bindings[i]? = some q →
      ∃ v, Ω.bindings[i]? = some (q.1, v) ∧ R v q.2 := by
    intro i q hq
    have hr := hb i
    rw [hq] at hr
    cases hget : Ω.bindings[i]? with
    | none => rw [hget] at hr; cases hr
    | some p =>
        rw [hget] at hr
        cases hr with
        | some hpq =>
            obtain ⟨hb₁, hR⟩ := hpq
            obtain ⟨b, v⟩ := p
            exact ⟨v, by rw [show q.1 = b from hb₁.symm], hR⟩
  have hlook : ∀ {i : Nat} {r' : Value}, Ω'.lookup i = some r' →
      ∃ b r, Ω.bindings[i]? = some (b, r) ∧ Ω'.bindings[i]? = some (b, r') ∧ R r r' := by
    intro i r' hl
    obtain ⟨⟨b, u⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨r, hr, hR⟩ := hpair hq
    exact ⟨b, r, hr, hq, hR⟩
  have hlen := Env.curFrame_bindings_length_of_frames hfr
  intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfro hfold
  obtain ⟨root', hl', hrd'⟩ : ∃ root', Ω'.lookup π'.pos = some root' ∧
      Read root' π'.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨b, r, hget, hget', hR⟩ := hlook hl'
  obtain ⟨c, hrc, hto⟩ := hmb hR hrd'
  have hlr : Ω.lookup π'.pos = some r := by
    simp only [Env.lookup, hget, Option.map_some]
  have hr₀ : EnvRead Ω π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := .base hlr hrc
  have hnv₀ : ¬ Ω.VisiblePath π' := by
    rintro ⟨x, u, hu, hvu⟩
    rw [hget] at hu
    cases hu
    exact hnv ⟨x, root', hget', hvis hR hvu⟩
  have hout₀ : Ω.OutsideCurFrame π' := by
    unfold Env.OutsideCurFrame at hout ⊢
    rw [hlen]
    exact hout
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π' α₀ := by
    refine hfold.imp_right fun hn hi => hn ?_
    obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hα⟩ := hi
    cases hrf with
    | base hl hrd =>
        rw [hpos, hlr] at hl
        cases hl
        obtain ⟨T', n', αs', τs', cs', ζ', φ', hrd''⟩ := hadt hR hrd (List.ne_nil_of_mem hα)
        exact ⟨π_f, e, S, T', n', αs', τs', cs', ηs, ζ', φ', hpos, hprojs,
          .base (by rw [hpos]; exact hl') hrd'', hα⟩
  have hnh : Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π' α₀ := by
    rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, ⟨x, u, hu, hvu⟩, hrf, hη, hυ,
      hvυ⟩
    rw [hpos, hget'] at hu
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases hrf with
    | base hl hrd =>
        rw [hpos, hl'] at hl
        cases hl
        obtain ⟨Q', k', S', T', n', αs', τs', υs', ηs', ζ', φ', υ', heq, hrd₀, hvQ', hη', hυ',
          hvυ'⟩ := hadtb hR hrd hvu hη hυ hvυ
        exact ⟨⟨π_f.pos, Q'⟩, k', S', T', n', αs', τs', υs', ηs', ζ', φ', υ', hpos,
          hprojs.trans heq, ⟨x, r, by rw [hpos]; exact hget, hvQ'⟩,
          .base (by rw [hpos]; exact hlr) hrd₀, hη', hυ', hvυ'⟩
  have hty : ∀ {Γ₀ : BC.LftCtx}, HasType D Δ Γ₀ ∅ c τ_p → HasType D Δ Γ₀ ∅ w τ_p := by
    intro Γ₀ ht
    unfold HasType at ht ⊢
    rw [hto]
    exact ht
  obtain ⟨h₁, h₂⟩ := h π' ℓ α₀ α τ_p_0 τ_p c hr₀ hnv₀ hout₀ hF hfro hfold₀
  exact ⟨fun hα => hty (h₁ (hα.imp_right hnh)), fun hα => hty (h₂ hα)⟩

/-- **Initial-view refinements** (`Env.InitialViews`, the shared preparation of a `match`): the
    BC views of the contents of the mutable borrows are kept. -/
theorem Env.CallerKillSteps.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γs : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env}
    (hfr : Ω.frames = Ω'.frames) (hrel : Env.InitialViews D Δ Γs Ω Ω')
    (h : Env.CallerKillSteps D Δ Γ F X Ω) : Env.CallerKillSteps D Δ Γ F X Ω' := by
  refine h.pointwise (R := LLBCA.InitialViews D Δ Γs) hfr hrel
    (fun hR hv => hR.visibleAlong hv) ?_ ?_ ?_
  · intro v v' P ℓ α₀ α τ_p_0 τ_p c' hR hr
    obtain ⟨r, hr₀, hrr⟩ := hR.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
    exact ⟨c, hr₀, hcc.toBC_eq⟩
  · intro v v' P T n αs τs cs ηs ζ φ hR hr _
    obtain ⟨s, hs, hrs⟩ := hR.read hr
    obtain ⟨ds, rfl, -⟩ := hrs.adt_fwd
    exact ⟨T, n, αs, τs, ds, ζ, φ, hs⟩
  · intro v v' Q k S T n αs τs υs ηs ζ φ υ α₀ hR hr hvQ hη hυ hvυ
    obtain ⟨r, hr₀, hrr⟩ := hR.read_back hr
    obtain ⟨cs, rfl, hcs⟩ := hrr.adt_back
    have hk := hcs.getElem? k
    rw [hυ] at hk
    obtain ⟨υ', hυ', hυυ⟩ : ∃ υ', cs[k]? = some υ' ∧ LLBCA.InitialViews D Δ Γs υ' υ := by
      revert hk
      cases cs[k]? with
      | none => intro hk; cases hk
      | some u => intro hk; cases hk with
        | some h => exact ⟨u, rfl, h⟩
    exact ⟨Q, k, S, T, n, αs, τs, cs, ηs, ζ, φ, υ', rfl, hr₀,
      hR.visibleAlongUpToFolded_back hvQ, hη, hυ', hυυ.visibleAlong_back hvυ⟩

/-! ### Across the body of a callee -/

/-- **The kill-steps of the frames below the caller across the body of a callee**, typed in the
    caller's context `Γ`, for the initial lifetimes frozen in the callee.

    TODO(selfref): Q5/Q6/Q9 (`reports/bc3-r15w2-restore.md`, Checkpoints 3–6). Proved steps:
    outer frames kept with no new hidden lifetime (`Env.CallerKillSteps.of_outFrames_eq`: writes,
    moves, mutable and reserved borrows in the current frame, `pushAnon`, current-frame
    retargetings and refinements), injective renamings fixing `Γ` and `F`
    (`Env.CallerKillSteps.substLifetimes`: reveal normalization, Reorg-SubstLifetimes along a
    permutation), the hidden shared-loan wraps (`wrap`), `EnlargeCyclicSets` (`enlargeCyclicSets`),
    the symbolic expansion of `Eval-Switch-Symbolic` (`expandFn`), the initial-view preparation of
    a `match` (`initialViews`, any pointwise change keeping the contents' BC views: `pointwise`),
    the pop and the shifts (`popFrame`, `shift_iff`, `of_afterCurFrame`). Missing:
    * Reorg-EndLifetimes on the outer frames: w1's `Env.KillStepsOutside.endLifetimes_outFrames`
      (`hdead` from `Γ.live ⊆` the frozen set of the step's context);
    * the cyclic preparation of a `match` (`Env.CyclicRepr`: the contents of the mutable borrows
      only lower in the step's own context);
    * Reorg-Fold in the callee: the hidden set grows, so the typings must be moved to a context with
      more live (fresh) lifetimes;
    * the statement quantifies over every derivation, so it also needs the Reorg-Subtype and
      loop-entry `EnvSubtype` steps, which may retarget the borrows of the outer frames (the open
      fact of `RetargetedBindings.pinFacts_selfref`). The realized bodies (`SourceBlockAt`) only
      change their outer frames by the steps above; restating this lemma for them (an
      `OutcomeFrame` conjunct, threaded with every `FrameTransport` result) removes this item. -/
theorem EvalBlock.callerKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_e Γ_b : BC.LftCtx}
    {Ω_e Ω_b : Env} {n : Nat} {b : BC.Block} {r : BC.Result}
    (hbody : EvalBlock D Δ Γ_e Ω_e n b (.state r Γ_b Ω_b))
    (hinv : Env.SimInvariant D Δ Γ_e [] Ω_e) (hfr : Γ.live ⊆ Γ_e.frozen)
    (hk : Env.CallerKillSteps D Δ Γ Γ_b.frozen Ω_e.hidden Ω_e.outFrames) :
    Env.CallerKillSteps D Δ Γ Γ_b.frozen Ω_b.hidden Ω_b.outFrames := by
  sorry

end BorrowCheck.LLBCA.Call

end
