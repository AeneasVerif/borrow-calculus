module

public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Dropping the hidden shared loans of the empty lifetime

`Env.ReorgInvariant.finish` exits the lifetime-ending phase at the **permissive**
well-formedness mode: `ReorgEnd-SharedLoan` retargets a shared loan of a dead
lifetime to `∅` while preserving its visibility, so the phase necessarily
produces *hidden* shared loans at `∅` whose only enclosing justifier is itself
dead — a shape the strict mode rejects, and one that no further retargeting can
repair (`report-proof-z20` §3.2–§3.5).

This module computes the closing drop of hidden shared loans at `∅`.
The drop leaves CRL retained currents fixed: ordinary annotated subtyping
does not modify them, and local well-formedness checks them permissively
even when the enclosing value is checked strictly.

* Outside a fixed CRL current, `Subtype-SharedLoan-Dead-Left` drops a shared loan
  of a dead lifetime irrespective of its visibility, and `Lft-Empty-Dead`
  gives `Γ ⊢ dead(∅)`.
* It leaves `Ω.toBC` **unchanged**: `toBC`'s hidden-SL case erases a hidden
  shared loan outright, so the dropped node had no BC image at all
  (`Value.toBC_dropDeadHidden`).
* Outside the fixed payloads, it is exactly sufficient: `Env.AllValidLifetimes`
  forces every *remaining* hidden shared loan to carry `some a` with `a` live,
  hence not dead, hence its
  permissive-mode justification is already the live-justifier disjunct — which
  is the strict-mode one. The drop is precisely the difference between the two
  modes (`Value.WellFormed.dropDeadHidden`).

The six **BC-invisible payloads** — the value under a `.var` wrapper and the
values retained by `CMB`, `PMB` and `CRL` — are left untouched: `Value.toBC`
erases them and `Subtype` carries them *invariantly*
(`Subtype-CyclicMutableBorrow`, `-PinnedMutableBorrow`, `-CyclicReservedLoan`), so the closing subtype
cannot modify them. The values retained by `DMB` and `DSB` are treated as the
value of a bottom (`Subtype-DeadMutableBorrow-Value`, `-DeadSharedBorrow-Value`).
They are exactly the payloads
`Value.WellFormed` checks at the permissive mode in either mode, so leaving them
alone is not merely allowed but required. -/

mutual
/-- Erase every hidden shared loan of the empty lifetime, structurally.

    The recursion deliberately stops at the six BC-invisible payloads. -/
noncomputable def Value.dropDeadHidden : Value → Value
  | .lit q lv => .lit q lv
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts => .resLoan res ℓ a₀ α p c.dropDeadHidden vis b₀ β f ts
  | .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f => .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f
  | .activatedResLoan α p c β f v => .activatedResLoan α p c β f v.dropDeadHidden
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f v.dropDeadHidden
  | .cyclicResLoan vis ℓ Α_c b₀ β f ts c => .cyclicResLoan vis ℓ Α_c b₀ β f ts c
  | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts
  | .var name v => .var name v
  | .tuple vs => .tuple (Values.dropDeadHidden vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p c => .mutBorrow ℓ α₀ α τ_p_0 τ_p c.dropDeadHidden
  | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c => .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v.dropDeadHidden)
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs => .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c => .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.dropDeadHidden τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.dropDeadHidden
  | .shrLoan false _ none v => v.dropDeadHidden
  | .shrLoan false ℓ (some a) v => .shrLoan false ℓ (some a) v.dropDeadHidden
  | .shrLoan true ℓ α v => .shrLoan true ℓ α v.dropDeadHidden
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ none => .deadShrBorrow α τ₀ τ none
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some v.dropDeadHidden)
  | .box v => .box v.dropDeadHidden
  | .adt T n? cons αs τs vs ηs ζ φ => .adt T n? cons αs τs (Values.dropDeadHidden vs) ηs ζ φ
  | .variants T n τs vs V => .variants T n τs (Values.dropDeadHidden vs) V
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some v.dropDeadHidden) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.dropDeadHidden τ_i_0 τ

noncomputable def Values.dropDeadHidden : List Value → List Value
  | [] => []
  | v :: vs => v.dropDeadHidden :: Values.dropDeadHidden vs
end

@[simp] theorem Value.dropDeadHidden_deadMutBorrow (α : Option Lifetime)
    (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v? : Option Value) :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).dropDeadHidden =
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (v?.map Value.dropDeadHidden) := by
  cases v? with
  | none => simp [Value.dropDeadHidden]
  | some => simp [Value.dropDeadHidden]

@[simp] theorem Value.dropDeadHidden_deadShrBorrow (α : Option Lifetime) (τ₀ τ : BC.Ty)
    (v? : Option Value) :
    (Value.deadShrBorrow α τ₀ τ v?).dropDeadHidden =
      .deadShrBorrow α τ₀ τ (v?.map Value.dropDeadHidden) := by
  cases v? with
  | none => simp [Value.dropDeadHidden]
  | some => simp [Value.dropDeadHidden]

/-- The pointwise environment-level drop: frames are left where they are. -/
noncomputable def Env.dropDeadHidden (Ω : Env) : Env :=
  ⟨Ω.elems.map fun e =>
    match e with
    | .binding b v => .binding b v.dropDeadHidden
    | .frame => .frame,
   Ω.upConstraints⟩

@[simp] theorem Env.upConstraints_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.upConstraints = Ω.upConstraints := rfl

@[simp] theorem Env.frames_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.frames = Ω.frames :=
  Env.frames_map _ (fun _ _ => ⟨_, _, rfl⟩) rfl Ω Ω.upConstraints

@[simp] theorem Env.bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.bindings =
      Ω.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.dropDeadHidden] using ih
          | binding b v => simpa [Env.dropDeadHidden] using ih

@[simp] theorem Env.outFrames_bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.outFrames.bindings =
      Ω.outFrames.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.dropDeadHidden, Env.outFrames] using
                Env.bindings_dropDeadHidden ⟨rest, ∅⟩
          | binding b v => exact ih

@[simp] theorem Env.curFrame_bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.curFrame.bindings =
      Ω.curFrame.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change (b, v.dropDeadHidden) :: (Env.mk rest U).dropDeadHidden.curFrame.bindings =
                (b, v.dropDeadHidden) ::
                  (Env.mk rest U).curFrame.bindings.map (fun p => (p.1, p.2.dropDeadHidden))
              exact congrArg (List.cons _) ih

@[simp] theorem Values.dropDeadHidden_length {vs : List Value} :
    (Values.dropDeadHidden vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [Values.dropDeadHidden, List.length_cons, ih]

mutual
/-- The drop keeps the hidden lists: it only erases shared loans. -/
theorem Value.hidden_dropDeadHidden : ∀ (v : Value), v.dropDeadHidden.hidden = v.hidden
  | .lit .. => rfl
  | .fnPtr .. => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden c
  | .resBorrow .. => rfl
  | .activatedResLoan _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden c
  | .activatedResBorrow _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden c
  | .cyclicResLoan .. => rfl
  | .cyclicResBorrow .. => rfl
  | .var .. => rfl
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Values.hidden_dropDeadHidden vs
  | .mutLoan .. => rfl
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden c
  | .pinnedMutBorrow .. => rfl
  | .deadMutBorrow _ _ _ _ _ none => rfl
  | .deadMutBorrow _ _ _ _ _ (some w) => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .cyclicMutLoan .. => rfl
  | .cyclicMutBorrow .. => rfl
  | .virtualMutLoan _ _ w _ _ => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .fakeMutLoan _ w => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .shrLoan false _ none w => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .shrLoan false _ (some _) w => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .shrLoan true _ _ w => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .shrBorrow .. => rfl
  | .deadShrBorrow _ _ _ none => rfl
  | .deadShrBorrow _ _ _ (some w) => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .box w => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.dropDeadHidden, Value.hidden]
      rw [Values.hidden_dropDeadHidden vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Values.hidden_dropDeadHidden vs
  | .bot none _ => rfl
  | .bot (some w) _ => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w
  | .ifThenElse _ _ w _ _ => by
      simp only [Value.dropDeadHidden, Value.hidden]
      exact Value.hidden_dropDeadHidden w

theorem Values.hidden_dropDeadHidden :
    ∀ (vs : List Value), Values.hidden (Values.dropDeadHidden vs) = Values.hidden vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.dropDeadHidden, Values.hidden]
      rw [Value.hidden_dropDeadHidden v, Values.hidden_dropDeadHidden vs]
end

mutual
/-- The drop keeps the folded values: it only erases shared loans. -/
theorem Value.folds_dropDeadHidden : ∀ (v : Value), v.dropDeadHidden.folds = v.folds
  | .lit .. => rfl
  | .fnPtr .. => rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden c
  | .resBorrow .. => rfl
  | .activatedResLoan _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden c
  | .activatedResBorrow _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden c
  | .cyclicResLoan .. => rfl
  | .cyclicResBorrow .. => rfl
  | .var .. => rfl
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Values.folds_dropDeadHidden vs
  | .mutLoan .. => rfl
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden c
  | .pinnedMutBorrow .. => rfl
  | .deadMutBorrow _ _ _ _ _ none => rfl
  | .deadMutBorrow _ _ _ _ _ (some w) => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .cyclicMutLoan .. => rfl
  | .cyclicMutBorrow .. => rfl
  | .virtualMutLoan _ _ w _ _ => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .fakeMutLoan _ w => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .shrLoan false _ none w => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .shrLoan false _ (some _) w => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .shrLoan true _ _ w => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .shrBorrow .. => rfl
  | .deadShrBorrow _ _ _ none => rfl
  | .deadShrBorrow _ _ _ (some w) => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .box w => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.dropDeadHidden, Value.folds]
      rw [Values.folds_dropDeadHidden vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.dropDeadHidden, Value.folds]
      rw [Values.folds_dropDeadHidden vs]
  | .bot none _ => rfl
  | .bot (some w) _ => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w
  | .ifThenElse _ _ w _ _ => by
      simp only [Value.dropDeadHidden, Value.folds]
      exact Value.folds_dropDeadHidden w

theorem Values.folds_dropDeadHidden :
    ∀ (vs : List Value), Values.folds (Values.dropDeadHidden vs) = Values.folds vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.dropDeadHidden, Values.folds]
      rw [Value.folds_dropDeadHidden v, Values.folds_dropDeadHidden vs]
end

mutual
/-- The drop keeps the fold anchors hidden. -/
theorem Value.anchorsHidden_dropDeadHidden :
    ∀ (v : Value), v.AnchorsHidden → v.dropDeadHidden.AnchorsHidden
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => Value.anchorsHidden_dropDeadHidden c h
  | .resBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c, h => Value.anchorsHidden_dropDeadHidden c h
  | .activatedResBorrow _ _ _ _ c, h => Value.anchorsHidden_dropDeadHidden c h
  | .cyclicResLoan .., h => h
  | .cyclicResBorrow .., h => h
  | .var .., h => h
  | .tuple vs, h => Values.anchorsHidden_dropDeadHidden vs h
  | .mutLoan .., h => h
  | .mutBorrow _ _ _ _ _ c, h => Value.anchorsHidden_dropDeadHidden c h
  | .pinnedMutBorrow .., h => h
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some _), _ => trivial
  | .cyclicMutLoan .., h => h
  | .cyclicMutBorrow .., h => h
  | .virtualMutLoan _ _ w _ _, h => Value.anchorsHidden_dropDeadHidden w h
  | .fakeMutLoan _ w, h => Value.anchorsHidden_dropDeadHidden w h
  | .shrLoan false _ none w, h => Value.anchorsHidden_dropDeadHidden w h
  | .shrLoan false _ (some _) w, h => Value.anchorsHidden_dropDeadHidden w h
  | .shrLoan true _ _ w, h => Value.anchorsHidden_dropDeadHidden w h
  | .shrBorrow .., h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some _), _ => trivial
  | .box w, h => Value.anchorsHidden_dropDeadHidden w h
  | .adt _ _ _ _ _ vs _ _ _, h => ⟨h.1, Values.anchorsHidden_dropDeadHidden vs h.2⟩
  | .variants _ _ _ vs _, h => Values.anchorsHidden_dropDeadHidden vs h
  | .bot none _, h => h
  | .bot (some _) _, _ => trivial
  | .ifThenElse _ _ w _ _, h => Value.anchorsHidden_dropDeadHidden w h

theorem Values.anchorsHidden_dropDeadHidden :
    ∀ (vs : List Value), Values.AnchorsHidden vs →
      Values.AnchorsHidden (Values.dropDeadHidden vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.anchorsHidden_dropDeadHidden v h.1, Values.anchorsHidden_dropDeadHidden vs h.2⟩
end

mutual
theorem Value.anchorsDead_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ (v : Value), v.AnchorsDead Γ → v.dropDeadHidden.AnchorsDead Γ
  | .lit .., h | .fnPtr .., h | .resBorrow .., h | .cyclicResLoan .., h | .cyclicResBorrow .., h
  | .var .., h | .mutLoan .., h | .pinnedMutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .shrBorrow .., h
  | .bot none _, h => h
  | .deadMutBorrow _ _ _ _ _ none, _ | .deadMutBorrow _ _ _ _ _ (some _), _
  | .deadShrBorrow _ _ _ none, _ | .deadShrBorrow _ _ _ (some _), _ => trivial
  | .bot (some _) _, _ => trivial
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h | .activatedResLoan _ _ _ _ _ c, h
  | .activatedResBorrow _ _ _ _ c, h | .mutBorrow _ _ _ _ _ c, h | .virtualMutLoan _ _ c _ _, h
  | .fakeMutLoan _ c, h | .shrLoan false _ none c, h | .shrLoan false _ (some _) c, h
  | .shrLoan true _ _ c, h | .box c, h | .ifThenElse _ _ c _ _, h =>
      Value.anchorsDead_dropDeadHidden c h
  | .tuple vs, h | .variants _ _ _ vs _, h => Values.anchorsDead_dropDeadHidden vs h
  | .adt _ _ _ _ _ vs _ _ _, h => ⟨h.1, Values.anchorsDead_dropDeadHidden vs h.2⟩

theorem Values.anchorsDead_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ (vs : List Value), Values.AnchorsDead Γ vs →
      Values.AnchorsDead Γ (Values.dropDeadHidden vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.anchorsDead_dropDeadHidden v h.1, Values.anchorsDead_dropDeadHidden vs h.2⟩
end

mutual
theorem Value.anchorsContained_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ (v : Value), v.AnchorsContained Γ → v.dropDeadHidden.AnchorsContained Γ
  | .lit .., h | .fnPtr .., h | .resBorrow .., h | .cyclicResLoan .., h | .cyclicResBorrow .., h
  | .var .., h | .mutLoan .., h | .pinnedMutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .shrBorrow .., h
  | .bot none _, h | .deadMutBorrow _ _ _ _ _ none, h | .deadShrBorrow _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some c), h | .deadShrBorrow _ _ _ (some c), h =>
      Value.anchorsContained_dropDeadHidden c h
  | .bot (some c) _, h => Value.anchorsContained_dropDeadHidden c h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h | .mutBorrow _ _ _ _ _ c, h | .virtualMutLoan _ _ c _ _, h =>
      ⟨Value.anchorsDead_dropDeadHidden c h.1, Value.anchorsContained_dropDeadHidden c h.2⟩
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h | .fakeMutLoan _ c, h
  | .shrLoan false _ none c, h | .shrLoan false _ (some _) c, h | .shrLoan true _ _ c, h
  | .box c, h | .ifThenElse _ _ c _ _, h => Value.anchorsContained_dropDeadHidden c h
  | .tuple vs, h | .adt _ _ _ _ _ vs _ _ _, h | .variants _ _ _ vs _, h =>
      Values.anchorsContained_dropDeadHidden vs h

theorem Values.anchorsContained_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ (vs : List Value), Values.AnchorsContained Γ vs →
      Values.AnchorsContained Γ (Values.dropDeadHidden vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.anchorsContained_dropDeadHidden v h.1, Values.anchorsContained_dropDeadHidden vs h.2⟩
end

/-- Dropping the dead hidden shared loans keeps the dead and contained fold anchors. -/
theorem Value.acKept_dropDeadHidden (v : Value) : v.ACKept v.dropDeadHidden := fun hd =>
  ⟨v.anchorsDead_dropDeadHidden hd, v.anchorsContained_dropDeadHidden⟩

theorem Env.hidden_dropDeadHidden (Ω : Env) : Ω.dropDeadHidden.hidden = Ω.hidden := by
  unfold Env.hidden
  rw [Env.bindings_dropDeadHidden]
  induction Ω.bindings with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [Value.hidden_dropDeadHidden, ih]

theorem Env.folds_dropDeadHidden (Ω : Env) : Ω.dropDeadHidden.folds = Ω.folds := by
  unfold Env.folds
  rw [Env.bindings_dropDeadHidden]
  induction Ω.bindings with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [Value.folds_dropDeadHidden, ih]

/-- The drop keeps `Env.hctx Γ Ω` (it keeps the folded values, hence `Γ^Ω`). -/
theorem Env.hctx_dropDeadHidden (Γ : BC.LftCtx) (Ω : Env) :
    Env.hctx Γ Ω.dropDeadHidden = Env.hctx Γ Ω :=
  id (Env.hctx_eq_of_folds (Env.folds_dropDeadHidden Ω))

theorem Values.dropDeadHidden_getElem {vs : List Value} {i : Nat}
    (hi : i < vs.length) :
    (Values.dropDeadHidden vs)[i]'(by simpa using hi) =
      vs[i].dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [Values.dropDeadHidden, List.getElem_cons_succ]
          exact ih (by simpa using hi)

theorem Values.dropDeadHidden_getElem? {vs : List Value} {i : Nat}
    {v : Value} (hget : vs[i]? = some v) :
    (Values.dropDeadHidden vs)[i]? = some v.dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons w vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simpa only [Values.dropDeadHidden, List.getElem?_cons_succ]
            using ih hget

theorem Values.dropDeadHidden_eq_map {vs : List Value} :
    Values.dropDeadHidden vs = vs.map Value.dropDeadHidden := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.dropDeadHidden, List.map_cons, ih]

/-! ### The BC image is unchanged -/

mutual
/-- **The drop leaves the BC view alone.** Every erased node is a *hidden*
    shared loan, which `toBC`'s hidden-SL case erases anyway, and every other
    clause is a congruence for `Value.toBC`. -/
theorem Value.toBC_dropDeadHidden :
    ∀ v : Value, v.dropDeadHidden.toBC = v.toBC
  | .lit .. => rfl
  | .fnPtr .. => rfl
  | .resLoan res _ _ _ _ c vis _ _ _ _ => by
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.dropDeadHidden, Value.toBC]
          | true => simp only [Value.dropDeadHidden, Value.toBC]
      | true => simp only [Value.dropDeadHidden, Value.toBC, Value.toBC_dropDeadHidden c]
  | .resBorrow .. => rfl
  | .activatedResLoan .. | .activatedResBorrow .. => by simp only [Value.dropDeadHidden, Value.toBC]
  | .cyclicResLoan vis .. => by
      cases vis with
      | false | true => simp only [Value.dropDeadHidden, Value.toBC]
  | .cyclicResBorrow .. => rfl
  | .var _ _ => rfl
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Values.dropDeadHidden_eq_map, List.map_map]
      exact congrArg BC.Ty.tuple (Values.toBC_dropDeadHidden vs)
  | .mutLoan _ _ _ _ _ _ => rfl
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden c]
  | .pinnedMutBorrow _ _ _ _ _ _ _ => rfl
  | .deadMutBorrow _ _ _ _ _ none => rfl
  | .deadMutBorrow _ _ _ _ _ (some _) => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .cyclicMutLoan _ _ _ _ _ _ => rfl
  | .cyclicMutBorrow _ _ _ _ _ _ _ _ => rfl
  | .virtualMutLoan _ _ _ _ _ => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .fakeMutLoan _ v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan false _ none v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan false _ (some _) v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan true _ _ v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrBorrow _ _ _ _ _ => rfl
  | .deadShrBorrow _ _ _ none => rfl
  | .deadShrBorrow _ _ _ (some _) => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .box v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .adt T n cons αs τs vs _ _ _ => by
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.dropDeadHidden, Value.toBC]
          | some hdr =>
              obtain ⟨lfts, θ₀⟩ := hdr
              simp only [Value.dropDeadHidden, Value.toBC]
      | true =>
          simp only [Value.dropDeadHidden, Value.toBC,
            Values.dropDeadHidden_eq_map, List.map_map]
          exact congrArg (BC.Ty.cons T n τs)
            (Values.toBC_dropDeadHidden vs)
  | .variants T n τs vs V => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Values.dropDeadHidden_eq_map, List.map_map]
      exact congrArg (fun l => BC.Ty.variants T τs (V.set n (some l)))
        (Values.toBC_dropDeadHidden vs)
  | .bot none _ => rfl
  | .bot (some _) _ => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .ifThenElse s b v τ_i_0 τ => by
      simp only [Value.dropDeadHidden, Value.toBC, Value.toBC_dropDeadHidden v]

theorem Values.toBC_dropDeadHidden :
    ∀ vs : List Value,
      vs.map (fun v => v.dropDeadHidden.toBC) = vs.map Value.toBC
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Value.toBC_dropDeadHidden v,
        Values.toBC_dropDeadHidden vs]
end

mutual
/-- The drop keeps the initial lifetimes: a dropped hidden shared loan has those of its
    content. -/
theorem Value.initLfts_dropDeadHidden :
    ∀ v : Value, v.dropDeadHidden.initLfts = v.initLfts
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .var _ _
  | .mutLoan .. | .pinnedMutBorrow .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none | .bot none _ => rfl
  | .resLoan res _ _ _ _ c vis _ _ _ _ => by
      cases res with
      | false | true =>
        cases vis with
        | false | true =>
          simp only [Value.dropDeadHidden, Value.initLfts, Value.initLfts_dropDeadHidden c]
  | .activatedResLoan .. | .activatedResBorrow .. | .virtualMutLoan .. => by
      simp only [Value.dropDeadHidden, Value.initLfts]
  | .cyclicResLoan vis .. => by
      cases vis with | false | true => simp only [Value.dropDeadHidden, Value.initLfts]
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.initLfts, Values.initLfts_dropDeadHidden vs]
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.initLfts, Value.initLfts_dropDeadHidden c]
  | .fakeMutLoan _ v | .shrLoan false _ none v | .shrLoan false _ (some _) v
  | .shrLoan true _ _ v | .box v | .ifThenElse _ _ v _ _ => by
      simp only [Value.dropDeadHidden, Value.initLfts, Value.initLfts_dropDeadHidden v]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false | true =>
        simp only [Value.dropDeadHidden, Value.initLfts, Values.initLfts_dropDeadHidden vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.dropDeadHidden, Value.initLfts, Values.initLfts_dropDeadHidden vs]
  | .bot (some _) _ | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) => by
      simp only [Value.dropDeadHidden, Value.initLfts]

theorem Values.initLfts_dropDeadHidden :
    ∀ vs : List Value, Values.initLfts (Values.dropDeadHidden vs) = Values.initLfts vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.dropDeadHidden, Values.initLfts, Value.initLfts_dropDeadHidden v,
        Values.initLfts_dropDeadHidden vs]
end

theorem Env.toBC_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.toBC = Ω.toBC := by
  unfold Env.toBC bindingsToBC
  rw [Env.curFrame_bindings_dropDeadHidden]
  refine congrArg BC.Env.mk ?_
  simp only [List.filterMap_map]
  refine List.filterMap_congr ?_
  intro p _
  cases hb : p.1 with
  | anon => simp [hb]
  | named x => simp [hb, Value.toBC_dropDeadHidden p.2]

/-- Dropping hidden empty-lifetime loans preserves the total functional image. -/
theorem ToBC.dropDeadHidden {v : Value} {τ : BC.Ty} (h : v.toBC = τ) :
    v.dropDeadHidden.toBC = τ :=
  (Value.toBC_dropDeadHidden v).trans h

/-! ### Typing and compatibility transport -/

theorem CompatType.dropDeadHidden {v : Value} {τ : BC.Ty}
    (h : CompatType D v τ) : CompatType D v.dropDeadHidden τ := by
  simpa only [CompatType, Value.toBC_dropDeadHidden] using h

theorem HasType.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Ty} (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α v.dropDeadHidden τ := by
  simpa only [HasType, Value.toBC_dropDeadHidden] using h

/-! ### Lifetime validity -/

mutual
theorem Value.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.dropDeadHidden.AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan .., h => h
  | .var _ _, h => h
  | .tuple vs, h =>
      Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ _, h => h
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := w) h.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, h => h
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrLoan false _ none w, h =>
      Value.AllValidLifetimes.dropDeadHidden (v := w) h.2
  | .shrLoan false _ (some _) w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2.2.2⟩
  | .box w, h => Value.AllValidLifetimes.dropDeadHidden (v := w) h
  | .adt _ _ _ αs _ vs _ _ _, h => by
      cases αs with
      | none => exact ⟨h.1, Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.2.2.2.2⟩
  | .variants _ _ _ vs _, h =>
      ⟨Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.1, h.2⟩
  | .bot none _, h => h
  | .bot (some w) _, h =>
      Value.AllValidLifetimes.dropDeadHidden (v := w) h
  | .ifThenElse s b v τ_i_0 τ, h =>
      ⟨Value.AllValidLifetimes.dropDeadHidden (v := v) h.1, h.2⟩

theorem Values.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.dropDeadHidden vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.dropDeadHidden (v := v) h.1,
        Values.AllValidLifetimes.dropDeadHidden (vs := vs) h.2⟩
end

mutual
/-- The drop keeps the lifetimes of the erased view valid: it only removes
    hidden loans, whose lifetimes the erasure ignores anyway. -/
theorem Value.AllValidLifetimes.erase_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ →
      v.dropDeadHidden.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan .., h => h
  | .var _ _, h => h
  | .tuple vs, h =>
      Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ _, h => h
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, h => h
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrLoan false _ none w, h =>
      Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2
  | .shrLoan false _ (some _) w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2.2.2⟩
  | .box w, h => Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h
  | .adt _ _ _ αs _ vs _ _ _, h => by
      cases αs with
      | none => exact ⟨h.1, Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h.2.2.2.2⟩
  | .variants _ _ _ vs _, h =>
      ⟨Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h.1, h.2⟩
  | .bot none _, h => h
  | .bot (some w) _, h =>
      Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h
  | .ifThenElse s b v τ_i_0 τ, h =>
      ⟨Value.AllValidLifetimes.erase_dropDeadHidden (v := v) h.1, h.2⟩

theorem Values.AllValidLifetimes.erase_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {vs : List Value},
      Values.AllValidLifetimes Γ
        (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)) →
      Values.AllValidLifetimes Γ
        (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes (Values.dropDeadHidden vs)))
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.erase_dropDeadHidden (v := v) h.1,
        Values.AllValidLifetimes.erase_dropDeadHidden (vs := vs) h.2⟩
end

theorem Env.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ Ω.dropDeadHidden := by
  unfold Env.AllValidLifetimes at h ⊢
  simp only [Value.AllValidLifetimes.hctx_iff] at h ⊢
  rw [Env.hidden_dropDeadHidden]
  intro p hp
  simp only [Env.bindings_dropDeadHidden, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact Value.AllValidLifetimes.dropDeadHidden (h q hq)

/-! ### Forgettability -/

mutual
/-- **Forgettability survives the drop.** Every clause is a congruence except
    `Forgettable-SharedLoan`, which puts no side condition on a *hidden* loan, so
    forgetting the erased node is exactly forgetting its content.

    `Forgettable` sits in a mutual block with `Subtype`, so `induction` is not
    available: the transport descends the *value* and inverts the derivation at
    each node. -/
theorem Forgettable.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (v : Value) {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γ Α inside v →
      Forgettable D Δ Γ Α inside v.dropDeadHidden
  | .lit .., _, _, h => h
  | .fnPtr .., _, _, h => h
  | .resBorrow .., _, _, h | .cyclicResBorrow .., _, _, h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, inside, h => by
      cases h with
      | resLoan hv ht hc hf =>
          cases hv
          exact .resLoan rfl (by simpa only [Value.toBC_dropDeadHidden] using ht)
            (Forgettable.dropDeadHidden c hc) hf
      | _ => simp only [reduceCtorEq] at *
  | .activatedResLoan _ _ _ _ _ c, Α, inside, h => by
      cases h with
      | activatedResLoan hv hf hc =>
          cases hv
          exact .activatedResLoan rfl hf (Forgettable.dropDeadHidden c hc)
      | _ => simp only [reduceCtorEq] at *
  | .activatedResBorrow _ _ _ _ c, Α, inside, h => by
      cases h with
      | activatedResBorrow hv hf hc =>
          cases hv
          exact .activatedResBorrow rfl hf (Forgettable.dropDeadHidden c hc)
      | _ => simp only [reduceCtorEq] at *
  | .cyclicResLoan .., Α, inside, h => by
      cases h with
      | cyclicResLoan hv hf => cases hv; exact .cyclicResLoan rfl hf
      | _ => simp only [reduceCtorEq] at *
  | .var _ _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, h => h
  | .deadMutBorrow _ _ _ _ _ none, _, _, h => h
  | .deadMutBorrow _ _ _ _ _ (some _), Α, inside, h => by
      cases h with
      | deadMutBorrow hv hf =>
          cases hv
          exact .deadMutBorrow rfl hf
      | _ => simp only [reduceCtorEq] at *
  | .cyclicMutLoan _ _ _ _ _ _, _, _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, h => h
  | .shrBorrow _ _ _ _ _, _, _, _ => .shrBorrow rfl
  | .deadShrBorrow _ _ _ none, _, _, _ => .deadShrBorrow rfl
  | .deadShrBorrow _ _ _ (some _), _, _, _ => .deadShrBorrow rfl
  | .bot none _, _, _, h => h
  | .bot (some _) _, _, _, _ => .bot rfl
  | .tuple vs, Α, inside, h => by
      cases h with
      | tuple hv hall =>
          cases hv
          exact .tuple (vs := Values.dropDeadHidden vs) rfl
            (Forgettables.dropDeadHidden vs hall)
      | _ => simp only [reduceCtorEq] at *
  | .mutBorrow _ _ _ _ _ c, Α, inside, h => by
      cases h with
      | mutBorrow hv hsub hinner =>
          cases hv
          exact .mutBorrow rfl
            (by simpa only [Value.toBC_dropDeadHidden] using hsub)
            (Forgettable.dropDeadHidden c hinner)
      | _ => simp only [reduceCtorEq] at *
  | .pinnedMutBorrow _ _ _ _ _ _ _, _, _, h => h
  | .virtualMutLoan _ _ w _ _, Α, inside, h => by
      cases h with
      | virtualMutLoan hv hbc hinner =>
          cases hv
          exact .virtualMutLoan rfl hbc (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan _ w, Α, inside, h => by
      cases h with
      | fakeMutLoan hv hguard hinner =>
          cases hv
          exact .fakeMutLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ none w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          simpa only [Value.dropDeadHidden]
            using Forgettable.dropDeadHidden w (by simpa only [Bool.false_eq_true, ↓reduceIte] using hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ (some _) w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true _ _ w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .box w, Α, inside, h => by
      cases h with
      | box hv hinner =>
          cases hv
          exact .box rfl (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .adt _ _ _ _ _ vs _ _ _, Α, inside, h => by
      cases h with
      | adt hv hd hlenα hlenτ hm hlenvs hcons hΓh hall =>
          cases hv
          exact .adt (vs := Values.dropDeadHidden vs) rfl hd hlenα hlenτ hm
            (by simpa using hlenvs) hcons hΓh
            (Forgettables.dropDeadHidden vs hall)
      | _ => simp only [reduceCtorEq] at *
  | .variants _ _ _ vs _, Α, inside, h => by
      cases h with
      | variants hv hall hbc =>
          cases hv
          exact .variants (vs := Values.dropDeadHidden vs) rfl
            (Forgettables.dropDeadHidden vs hall) hbc
      | _ => simp only [reduceCtorEq] at *
  | .ifThenElse s b v τ_i_0 τ, Α, inside, h => by
      cases h with
      | ifThenElse hv hc ht =>
          cases hv
          exact .ifThenElse rfl (Forgettable.dropDeadHidden v hc) ht
      | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | box hv | adt hv | bot hv | fnPtr hv | variants hv => cases hv

/-- The list companion of `Forgettable.dropDeadHidden`. -/
theorem Forgettables.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet} {inside : Bool},
      (∀ i (hi : i < vs.length), Forgettable D Δ Γ Α inside vs[i]) →
      ∀ i (hi : i < (Values.dropDeadHidden vs).length),
        Forgettable D Δ Γ Α inside (Values.dropDeadHidden vs)[i]
  | [], _, _, _, i, hi => absurd hi (by simp [Values.dropDeadHidden])
  | v :: vs, Α, inside, hall, 0, _ =>
      Forgettable.dropDeadHidden v (hall 0 (by simp))
  | v :: vs, Α, inside, hall, (i + 1), hi =>
      Forgettables.dropDeadHidden vs
        (fun j hj => hall (j + 1) (by simpa using hj)) i
        (by simpa using hi)
end

/-! ### Well-formedness: the permissive mode becomes the strict one -/

/-- A function pointer that is permissively well formed, and whose lifetimes are
    valid, is strictly well formed: the conditions (*) of the permissive mode are
    stated for the instantiation whose dead lifetimes are replaced by `∅`, which
    is the instantiation itself when its lifetimes are valid. -/
theorem Value.WellFormed.fnPtr_strict_of_permissive (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {f : String} {τs : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty}
    (hall : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α true) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α false :=
  h.fnPtr_toStrict hD hall

mutual
/-- **The drop is exactly the difference between the two well-formedness
    modes.**

    `allowDead` reaches `Value.WellFormed` only through the hidden shared-loan
    clause, whose permissive disjunct is `Γ ⊢ dead(α?)`. `Env.AllValidLifetimes`
    forces every hidden shared loan that the drop *keeps* to carry `some a` with
    `a` live, so that disjunct is unavailable there and the justification is
    already the strict one; every loan for which it is available carries `∅` and
    is erased.

    The three BC-invisible payloads are checked at the permissive mode in either
    mode, so leaving them untouched is exactly right. -/
theorem Value.WellFormed.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    :
    ∀ (v : Value) {Α : BC.LftSet},
      v.AllValidLifetimes Γ →
      v.WellFormed D Δ Γ Α true →
      v.dropDeadHidden.WellFormed D Δ Γ Α false
  | .lit .., _, _, h => h
  | .fnPtr .., _, hall, h => Value.WellFormed.fnPtr_strict_of_permissive hD hall h
  | .resBorrow .., _, _, h => h
  | .cyclicResBorrow .., _, hall, h => ⟨h.1, CyclicCover.of_live h.2.1 hall.2.2.1, h.2.2⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, hall, h => by
      refine ⟨h.1, h.2.1, h.2.2.1,
        Value.WellFormed.dropDeadHidden hD c hall.2.2.2.2.1 h.2.2.2.1,
        CompatType.dropDeadHidden h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        ?_, h.2.2.2.2.2.2.2.2⟩
      intro hv
      obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 hv
      exact ⟨hd, HasType.dropDeadHidden ht, Forgettable.dropDeadHidden c hf⟩
  | .activatedResLoan _ _ _ _ _ c, Α, hall, h =>
      ⟨h.1, h.2.1, Value.WellFormed.dropDeadHidden hD c hall.2.2.1 h.2.2.1,
        HasType.dropDeadHidden h.2.2.2⟩
  | .activatedResBorrow _ _ _ _ c, Α, hall, h =>
      ⟨h.1, Value.WellFormed.dropDeadHidden hD c hall.2.2.1 h.2.1, HasType.dropDeadHidden h.2.2⟩
  | .cyclicResLoan .., _, _, h => h
  | .var _ _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, h => h
  | .deadMutBorrow _ _ _ _ _ none, _, _, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), Α, hall, h => by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hwv⟩ := h
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, Forgettable.dropDeadHidden w hf,
        CompatType.dropDeadHidden hct,
        Value.WellFormed.dropDeadHidden hD w hall.2.2.2.2.2 hwv⟩
  | .cyclicMutLoan _ _ _ _ _ _, _, hall, h => ⟨h.1, CyclicCover.of_live h.2.1 hall.2.1, h.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, h => h
  | .shrBorrow _ _ _ _ _, _, _, h => h
  | .deadShrBorrow _ _ _ none, _, _, h => h
  | .deadShrBorrow _ _ _ (some w), Α, hall, h => by
      obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hwv⟩ := h
      exact ⟨h₁, h₂, h₃, h₄, Forgettable.dropDeadHidden w hf,
        CompatType.dropDeadHidden hct,
        Value.WellFormed.dropDeadHidden hD w hall.2.2.2 hwv⟩
  | .bot none _, _, _, h => h
  | .tuple vs, Α, hall, h =>
      Values.WellFormed.dropDeadHidden hD vs hall h
  | .mutBorrow _ _ _ _ _ c, Α, hall, h =>
      ⟨h.1, CompatType.dropDeadHidden h.2.1, h.2.2.1,
        Value.WellFormed.dropDeadHidden hD c hall.2.2.2.2 h.2.2.2.1,
        h.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ _, _, _, h => h
  | .virtualMutLoan _ _ w _ _, Α, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD w hall.2.2.1 h.1,
        h.2.1, HasType.dropDeadHidden h.2.2.1, h.2.2.2.1,
        Forgettable.dropDeadHidden w h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .fakeMutLoan _ w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall.2 h
  | .box w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall h
  | .bot (some w) _, Α, hall, h =>
      ⟨Forgettable.dropDeadHidden w h.1, CompatType.dropDeadHidden h.2.1,
        Value.WellFormed.dropDeadHidden hD w hall h.2.2.1, h.2.2.2⟩
  | .shrLoan false _ none w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall.2 h.2
  | .shrLoan false _ (some a) w, Α, hall, h => by
      refine ⟨fun _ => ?_,
        Value.WellFormed.dropDeadHidden hD w hall.2 h.2⟩
      rcases h.1 rfl with ⟨_, hdead⟩ | hjust
      · exact absurd (BC.LftValid_some.mp hall.1) hdead.not_live
      · exact Or.inr hjust
  | .shrLoan true _ _ w, Α, hall, h =>
      ⟨by simp, Value.WellFormed.dropDeadHidden hD w hall.2 h.2⟩
  | .adt _ _ _ αs _ vs _ _ _, _Α, hall, h => by
      obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hlt, hcons₃, hnc, hclause⟩ := h
      have hfieldsLive : Values.AllValidLifetimes Γ vs := by
        cases αs with
        | none => exact hall.2
        | some hdr =>
            obtain ⟨lfts, θ₀⟩ := hdr
            exact hall.2.2.2.2
      obtain ⟨hlen, hcompat, htyped, hwfs, hargs⟩ := hclause
      refine ⟨T_d, hd, hshape, hlenα, hlenτ, hlt, hcons₃, hnc, ?_⟩
      dsimp only
      refine ⟨by simpa using hlen, fun k hk hk' => ?_, fun hcons k hk hk' => ?_,
        Values.WellFormed.dropDeadHidden hD vs hfieldsLive hwfs, hargs⟩
      · have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact CompatType.dropDeadHidden (hcompat k hk₀ hk')
      · have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact HasType.dropDeadHidden (htyped hcons k hk₀ hk')
  | .variants _ _ _ vs _, _Α, hall, h => by
      obtain ⟨hVn, ⟨T_d, hd, hlt, hbc, hfields⟩, hvals⟩ := h
      refine ⟨hVn, ⟨T_d, hd, hlt, hbc, ?_⟩,
        Values.WellFormed.dropDeadHidden hD vs hall.1 hvals⟩
      intro τf hτf
      obtain ⟨hlen, hcompat⟩ := hfields τf hτf
      refine ⟨by simpa using hlen, fun k hk hk' => ?_⟩
      have hk₀ : k < vs.length := by simpa using hk
      rw [Values.dropDeadHidden_getElem hk₀]
      exact CompatType.dropDeadHidden (hcompat k hk₀ hk')
  | .ifThenElse s b v τ_i_0 τ, Α, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD v hall.1 h.1, h.2.1, CompatType.dropDeadHidden h.2.2.1,
        h.2.2.2⟩

/-- The list companion of `Value.WellFormed.dropDeadHidden`. -/
theorem Values.WellFormed.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.AllValidLifetimes Γ vs →
      Values.WellFormed D Δ Γ Α vs true →
      Values.WellFormed D Δ Γ Α (Values.dropDeadHidden vs) false
  | [], _, _, _ => trivial
  | v :: vs, _, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD v hall.1 h.1,
        Values.WellFormed.dropDeadHidden hD vs hall.2 h.2⟩
end

/-! ### The subtyping derivation -/

mutual
/-- The one-step subtype certificate. Each erased node is discharged by
    `Subtype-SharedLoan-Dead-Left` at `Lft-Empty-Dead`; every other node is the
    congruence rule for its own shape, and the three BC-invisible payloads are
    reached by `Subtype-Refl`.

    The guard of `Subtype-SharedLoan` — `vis' = false → dead(β?) ∨ ∃ γ ∈ Α,
    β? ≤ γ` — is the permissive well-formedness clause with its liveness
    requirement forgotten. -/
theorem Subtype.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (v : Value) {Α : BC.LftSet} {Λ : Finset LoanId},
      v.WellFormed D Δ Γ Α true →
      Subtype D Δ Γ Α Λ v v.dropDeadHidden
  | .lit .., _, _, _ => .refl rfl
  | .fnPtr .., _, _, _ => .refl rfl
  | .resBorrow .., _, _, _ | .cyclicResBorrow .., _, _, _ => .refl rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, Λ, h =>
      .resLoan rfl rfl (.refl) (.refl) (.refl)
        (Subtype.dropDeadHidden c h.2.2.2.1) ⟨[], by simp⟩ h.2.2.2.2.2.2.1
        (fun hv => (h.2.2.2.2.2.2.2.1 hv).1)
        (fun hv => Forgettable.dropDeadHidden c (h.2.2.2.2.2.2.2.1 hv).2.2)
        (fun hv => HasType.dropDeadHidden (h.2.2.2.2.2.2.2.1 hv).2.1)
        h.2.2.2.2.2.2.2.2.1
  | .activatedResLoan _ _ _ _ _ c, Α, Λ, h =>
      .activatedResLoan rfl rfl (.refl) h.1
        (Subtype.dropDeadHidden c h.2.2.1) (HasType.dropDeadHidden h.2.2.2)
  | .activatedResBorrow _ _ _ _ c, Α, Λ, h =>
      .activatedResBorrow rfl rfl (.refl)
        (Subtype.dropDeadHidden c h.2.1) (HasType.dropDeadHidden h.2.2)
  | .cyclicResLoan .., _, _, _ => .refl rfl
  | .var _ _, _, _, _ => .refl rfl
  | .mutLoan _ _ _ _ _ _, _, _, _ => .refl rfl
  | .deadMutBorrow _ _ _ _ _ none, _, _, _ => .refl rfl
  | .deadMutBorrow _ _ _ _ _ (some w), Α, Λ, h =>
      .deadMutBorrowValue rfl rfl (BC.LftLe.refl) (.refl) (.refl)
        (Subtype.dropDeadHidden w h.2.2.2.2.2.2.2.2.2)
        (Forgettable.dropDeadHidden w h.2.2.2.2.2.2.2.1)
        (CompatType.dropDeadHidden h.2.2.2.2.2.2.2.2.1)
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _ => .refl rfl
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _ => .refl rfl
  | .shrBorrow _ _ _ _ _, _, _, _ => .refl rfl
  | .deadShrBorrow _ _ _ none, _, _, _ => .refl rfl
  | .deadShrBorrow _ _ _ (some w), Α, Λ, h =>
      .deadShrBorrowValue rfl rfl (BC.LftLe.refl) (.refl)
        (Subtype.dropDeadHidden w h.2.2.2.2.2.2)
        (Forgettable.dropDeadHidden w h.2.2.2.2.1)
        (CompatType.dropDeadHidden h.2.2.2.2.2.1)
  | .bot none _, _, _, _ => .refl rfl
  | .mutBorrow _ _ _ _ _ c, Α, Λ, h =>
      .mutBorrow rfl rfl (.refl) (.refl)
        (Subtype.dropDeadHidden c h.2.2.2.1)
  | .pinnedMutBorrow _ _ _ _ _ _ _, _, _, _ => .refl rfl
  | .fakeMutLoan _ w, Α, Λ, h =>
      .fakeMutLoan rfl rfl (.refl) (Subtype.dropDeadHidden w h)
  | .box w, Α, Λ, h =>
      .box rfl rfl (Subtype.dropDeadHidden w h)
  | .shrLoan false _ none w, Α, Λ, h =>
      .shrLoanDeadLeft rfl (.emptyDead rfl) (Subtype.dropDeadHidden w h.2)
  | .shrLoan false _ (some a) w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl)
        (fun _ => ((h.1 rfl).imp And.right
          (fun hj => ⟨hj.choose, hj.choose_spec.1, hj.choose_spec.2.1⟩)))
        (Subtype.dropDeadHidden w h.2)
  | .shrLoan true _ _ w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl) (by simp)
        (Subtype.dropDeadHidden w h.2)
  | .bot (some w) _, Α, Λ, h =>
      .botBotValue rfl rfl (.refl) (Subtype.dropDeadHidden w h.2.2.1)
        (Forgettable.dropDeadHidden w h.1)
        (CompatType.dropDeadHidden h.2.1)
  | .virtualMutLoan _ _ w _ _, Α, Λ, h => by
      exact .virtualMutLoan rfl rfl (.refl) (List.prefix_rfl)
        (Subtype.dropDeadHidden w h.1) h.2.2.2.1
        (by simpa only [HasType, Value.toBC_dropDeadHidden] using h.2.2.1)
        (Forgettable.of_empty_alpha
          (Forgettable.dropDeadHidden w h.2.2.2.2.1))
  | .tuple vs, Α, Λ, h => by
      refine .tuple (vs' := Values.dropDeadHidden vs) rfl rfl
        (by simp) (fun i hi => ?_)
      rw [Values.dropDeadHidden_getElem hi]
      exact Subtypes.dropDeadHidden vs h i hi _
  | .adt T n cons αs τs vs ηs ζ φ, Α, Λ, h => by
      obtain ⟨T_d, hd, hshape, hα, hτ, hlt, hcons₃, hnc, hclause⟩ := h
      obtain ⟨-, -, htyped, hwfs, -⟩ := hclause
      refine .adt (vs' := Values.dropDeadHidden vs) rfl rfl hshape hshape
        rfl (fun _ _ => .refl) ?_ ?_ ?_ ?_ (fun hne => absurd rfl hne) (by simp)
        (fun k hk => ?_) (fun hcons => ?_)
      · intro lfts θ lfts' θ' hleft hright
        have he := Option.some.inj (hleft.symm.trans hright)
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨rfl, .reflOld rfl⟩
      · intro hη
        cases cons with
        | false => exact ⟨rfl, rfl⟩
        | true => exact absurd (hcons₃ rfl).1 hη
      · cases cons with
        | false => simp
        | true => simp [(hcons₃ rfl).2.2]
      · cases cons with
        | false => simp
        | true => simp [(hcons₃ rfl).2.1]
      · rw [Values.dropDeadHidden_getElem hk]
        exact Subtypes.dropDeadHidden vs hwfs k hk _
      · subst cons
        cases αs with
        | none => simp at hshape
        | some hdr =>
            obtain ⟨lfts, θ₀⟩ := hdr
            refine ⟨T_d, lfts, θ₀, rfl, fun h => absurd h (by decide), hd, (hα lfts θ₀ rfl).1, hlt,
              (hnc rfl).1, ?_⟩
            intro σ hσ k hk hk'
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at htyped
            subst hσ
            have hk₀ : k < vs.length := by simpa using hk
            have hkf : k < (T_d.fieldTypesExists n lfts τs (ηs.map some)).length := by
              simpa [BC.TypeDecl.fieldTypesExists, BC.Constructor.types] using hk'
            have htk := HasType.dropDeadHidden (htyped trivial k hk₀ hkf)
            rw [Values.dropDeadHidden_getElem hk₀]
            simp only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map] at htk
            exact htk
  | .variants T n τs vs V, Α, Λ, h => by
      obtain ⟨hnone, ⟨T_d, hd, -, hV, -⟩, hvs⟩ := h
      exact Subtype.variants_same (vs' := Values.dropDeadHidden vs) hd hV.toL hnone (by simp)
        (fun k hk => by
          rw [Values.dropDeadHidden_getElem hk]
          exact Subtypes.dropDeadHidden vs hvs k hk _)
  | .ifThenElse s b v τ_i_0 τ, Α, Λ, h =>
      .ifThenElse rfl rfl (Subtype.dropDeadHidden v h.1) (.refl)

/-- The list companion of `Subtype.dropDeadHidden`. -/
theorem Subtypes.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.WellFormed D Δ Γ Α vs true →
      ∀ (i : Nat) (hi : i < vs.length) (Λ : Finset LoanId),
        Subtype D Δ Γ Α Λ vs[i] vs[i].dropDeadHidden
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | v :: vs, Α, h, 0, _, Λ => Subtype.dropDeadHidden v h.1
  | v :: vs, Α, h, (i + 1), hi, Λ =>
      Subtypes.dropDeadHidden vs h.2 i (by simpa using hi) Λ
end

/-! ### Reflecting reads back across the drop

The drop deletes `PathElem.loan` steps, so a read into the image has to be
traced back to a read into the source. The correspondence carries an
**unavoidable disjunction**: at the three BC-invisible payloads the drop is the
identity on the *whole* subtree, so the reached value is the source node itself
rather than its image. -/

theorem Values.dropDeadHidden_getElem?_inv {vs : List Value} {i : Nat}
    {u : Value} (hget : (Values.dropDeadHidden vs)[i]? = some u) :
    ∃ w : Value, vs[i]? = some w ∧ u = w.dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp [Values.dropDeadHidden] at hget
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [Values.dropDeadHidden, List.getElem?_cons_zero,
            Option.some.injEq] at hget
          exact ⟨v, rfl, hget.symm⟩
      | succ i =>
          simp only [Values.dropDeadHidden, List.getElem?_cons_succ] at hget
          obtain ⟨w, hw, hu⟩ := ih hget
          exact ⟨w, by simpa using hw, hu⟩

mutual
/-- Every read into the dropped value comes from a read into the source. -/
theorem Read.dropDeadHidden_reflect :
    ∀ (v : Value) {Q : PathElems} {u : Value},
      Read v.dropDeadHidden Q u →
      ∃ (Q' : PathElems) (u' : Value),
        Read v Q' u' ∧ (u = u'.dropDeadHidden ∨ u = u')
  | .lit .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .fnPtr .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .resBorrow .., Q, u, h | .cyclicResBorrow .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | resLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .resLoan rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResLoan _ _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | activatedResLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResLoan rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResBorrow _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | activatedResBorrow hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResBorrow rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .cyclicResLoan .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .var _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutLoan _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadMutBorrow _ _ _ _ _ none, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadMutBorrow _ _ _ _ _ (some w), Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | deadMutBorrow hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.bot :: Q', u', .deadMutBorrow rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .cyclicMutLoan _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .shrBorrow _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadShrBorrow _ _ _ none, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadShrBorrow _ _ _ (some w), Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | deadShrBorrow hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.bot :: Q', u', .deadShrBorrow rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .bot none _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutBorrow _ _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | derefMutBorrow hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect c hinner
          exact ⟨.deref :: Q', u', .derefMutBorrow rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .pinnedMutBorrow _ _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .virtualMutLoan _ _ w _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | virtualMutLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .virtualMutLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan _ w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fakeMutLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .fakeMutLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .box w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | derefBox hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.deref :: Q', u', .derefBox rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .bot (some w) _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | bot hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.bot :: Q', u', .bot rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ none w, Q, u, h => by
      obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w h
      exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
  | .shrLoan false _ (some _) w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | shrLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true _ _ w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | shrLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .tuple vs, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fieldTuple hv hget hq hinner =>
          cases hv
          obtain ⟨w, hw, rfl⟩ := Values.dropDeadHidden_getElem?_inv hget
          obtain ⟨Q', u', hread, hd⟩ :=
            Reads.dropDeadHidden_reflect vs hw hinner
          exact ⟨.field _ :: Q', u', .fieldTuple rfl hw rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .adt _ _ _ _ _ vs _ _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fieldAdt hv hget hq hinner =>
          cases hv
          obtain ⟨w, hw, rfl⟩ := Values.dropDeadHidden_getElem?_inv hget
          obtain ⟨Q', u', hread, hd⟩ :=
            Reads.dropDeadHidden_reflect vs hw hinner
          exact ⟨.field _ :: Q', u', .fieldAdt rfl hw rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .variants _ _ _ vs _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fieldVariants hv hget hq hinner =>
          cases hv
          obtain ⟨w, hw, rfl⟩ := Values.dropDeadHidden_getElem?_inv hget
          obtain ⟨Q', u', hread, hd⟩ :=
            Reads.dropDeadHidden_reflect vs hw hinner
          exact ⟨.field _ :: Q', u', .fieldVariants rfl hw rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .ifThenElse s b v τ_i_0 τ, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | ifThenElse hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect v hi
          exact ⟨.ifThenElse :: Q', u', .ifThenElse rfl rfl hr, hd⟩
      | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv
      | deadMutBorrow hv | deadShrBorrow hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv

/-- The list companion of `Read.dropDeadHidden_reflect`. -/
theorem Reads.dropDeadHidden_reflect :
    ∀ (vs : List Value) {i : Nat} {w : Value}, vs[i]? = some w →
      ∀ {Q : PathElems} {u : Value},
        Read w.dropDeadHidden Q u →
        ∃ (Q' : PathElems) (u' : Value),
          Read w Q' u' ∧ (u = u'.dropDeadHidden ∨ u = u')
  | [], i, w, hget, _, _, _ => absurd hget (by simp)
  | v :: vs, 0, w, hget, Q, u, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact Read.dropDeadHidden_reflect v h
  | _ :: vs, (i + 1), w, hget, Q, u, h =>
      Reads.dropDeadHidden_reflect vs
        (by simpa using hget) h
end

/-! ### Peeling a dropped stack off a recovered head

The source node whose image is a `MB` / `SB` need not be that node itself: the
drop may have erased a stack of hidden shared loans above it. Those are recovered
by extending the path with `PathElem.loan` steps. -/

theorem Value.dropDeadHidden_eq_mutBorrow :
    ∀ (v : Value) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {c : Value},
      v.dropDeadHidden = .mutBorrow ℓ α₀ α τ_p_0 τ_p c →
      ∃ (Q : PathElems) (c' : Value),
        Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')
  | .resLoan .., _, _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, _, h | .activatedResBorrow .., _, _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .mutBorrow _ _ _ _ _ c', _, _, _, _, _, _, h => by
      cases h
      exact ⟨[], c', .base rfl rfl⟩
  | .pinnedMutBorrow _ _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan false _ none w, _, _, _, _, _, _, h => by
      obtain ⟨Q, c', hread⟩ := Value.dropDeadHidden_eq_mutBorrow w h
      exact ⟨.loan :: Q, c', .shrLoan rfl rfl hread⟩
  | .lit .., _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .fnPtr .., _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _ none, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _ (some _), _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _ none, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _ (some _), _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .variants _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .ifThenElse .., _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h

theorem Value.dropDeadHidden_eq_shrBorrow :
    ∀ (v : Value) {ℓ : LoanId} {α₀ : Lifetime}
      {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty},
      v.dropDeadHidden = .shrBorrow ℓ α₀ τ₀ α τ →
      ∃ Q : PathElems, Read v Q (.shrBorrow ℓ α₀ τ₀ α τ)
  | .resLoan .., _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, h | .activatedResBorrow .., _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, h => by
      cases h
      exact ⟨[], .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, h => by
      obtain ⟨Q, hread⟩ := Value.dropDeadHidden_eq_shrBorrow w h
      exact ⟨.loan :: Q, .shrLoan rfl rfl hread⟩
  | .lit .., _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .fnPtr .., _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .mutBorrow _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .pinnedMutBorrow _ _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _ none, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _ (some _), _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _ none, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _ (some _), _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _ _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .variants _ _ _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .ifThenElse .., _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h

/-- A mutable borrow found in the image is a mutable borrow of the source, up to
    a stack of erased hidden shared loans. -/
theorem Read.dropDeadHidden_mutBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {c : Value} (h : Read v.dropDeadHidden Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c)) :
    ∃ (Q' : PathElems) (c' : Value),
      Read v Q' (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, c', hpeel⟩ := Value.dropDeadHidden_eq_mutBorrow u' hd.symm
    exact ⟨Q' ++ Qp, c', hread.append hpeel⟩
  · exact ⟨Q', c, by rw [← hd] at hread; exact hread⟩

/-- The same for a shared borrow, which the drop leaves untouched. -/
theorem Read.dropDeadHidden_shrBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty}
    (h : Read v.dropDeadHidden Q (.shrBorrow ℓ α₀ τ₀ α τ)) :
    ∃ Q' : PathElems, Read v Q' (.shrBorrow ℓ α₀ τ₀ α τ) := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, hpeel⟩ := Value.dropDeadHidden_eq_shrBorrow u' hd.symm
    exact ⟨Q' ++ Qp, hread.append hpeel⟩
  · exact ⟨Q', by rw [← hd] at hread; exact hread⟩

theorem Value.MutBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : v.MutBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hread
  obtain ⟨Q', c', hsource⟩ := Read.dropDeadHidden_mutBorrow hread
  exact h hsource

theorem Value.SharedBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : v.SharedBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ τ₀ α τ hread
  obtain ⟨Q', hsource⟩ := Read.dropDeadHidden_shrBorrow hread
  exact h hsource

/-! ### The environment-level step

The drop is one `Reorg-Subtype`. Every field of `Env.WellFormed` beyond
`bindingsWf` is cross-value and is re-established by the existing
`RetargetedBindings` machinery, which the drop instantiates binding by binding.
Only `bindingsWf`, `allLive`, the three `Linked` obligations and the per-binding
`Subtype` derivation are specific to the drop. -/

private theorem dropBindingsAux {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true) :
    ∀ (pre suffix : List (Binder × Value)) (Λ : Finset LoanId),
      Ω.bindings = pre ++ suffix →
      RetargetedBindings D Δ Γ Ω Λ suffix
        (suffix.map fun p => (p.1, p.2.dropDeadHidden)) := by
  intro pre suffix
  induction suffix generalizing pre with
  | nil => intro Λ _; exact .nil
  | cons head tail ih =>
      intro Λ hbindings
      obtain ⟨b, v⟩ := head
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by
          unfold Env.lookup
          rw [hget]
          rfl) (Read.base rfl rfl)
      have hal_v : Value.AllValidLifetimes (Env.hctx Γ Ω) v :=
        hwf.allLive_read_hctx hread
      have hwt_v : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ v true :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hwt_out : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ v.dropDeadHidden :=
        Value.WellFormed.dropDeadHidden hwf.declsWf v hal_v hwt_v
      have hborrow_v : v.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω := by
        intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hr
        exact hwf.mbToMlH (hread.append hr)
      have hshared_v : v.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω := by
        intro Q ℓ α₀ τ₀ α τ hr
        exact hwf.sbToSlH (hread.append hr)
      have hbindings_tail :
          Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      exact .cons
        ⟨rfl,
          fun _ hforget => Forgettable.dropDeadHidden v hforget,
          Subtype.dropDeadHidden v hwt_v,
          Value.AllValidLifetimes.dropDeadHidden hal_v,
          hwt_out, hwt_out.mutLoanLinked (hD := hwf.declsWf),
          hborrow_v.dropDeadHidden, hshared_v.dropDeadHidden, v.acKept_dropDeadHidden⟩
        (Subtype.dropDeadHidden v hwt_v)
        (ih (pre ++ [(b, v)]) _ hbindings_tail)

/-- The drop, as a `RetargetedBindings` bundle over the whole environment. -/
theorem Env.dropDeadHidden_retargets {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω.dropDeadHidden.bindings := by
  rw [Env.bindings_dropDeadHidden]
  exact dropBindingsAux hwf [] Ω.bindings Ω.loanSet (by simp)

/-- Dropping dead hidden shared loans keeps `hidden_wf`. -/
theorem Env.HiddenWf.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env} (hhidden : Env.HiddenWf Γ Ω) :
    Env.HiddenWf Γ Ω.dropDeadHidden := by
  have hh := Env.hidden_dropDeadHidden Ω
  refine ⟨hh ▸ hhidden.1, hh ▸ hhidden.2.1, ?_, ?_⟩
  · intro x v hv
    rw [hh]
    rw [Env.bindings_dropDeadHidden] at hv
    obtain ⟨⟨b, w⟩, hw, he⟩ := List.mem_map.mp hv
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Value.toBC_dropDeadHidden]
    exact hhidden.2.2.1 x w hw
  · intro b v hv
    rw [Env.bindings_dropDeadHidden] at hv
    obtain ⟨⟨b', w⟩, hw, he⟩ := List.mem_map.mp hv
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Value.anchorsHidden_dropDeadHidden w (hhidden.2.2.2 b' w hw)

/-- Dropping dead hidden shared loans keeps the outer frames frozen. -/
theorem Env.OuterFramesFrozen.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env}
    (hfrozen : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ Ω.dropDeadHidden := by
  intro x v hp
  rw [Env.outFrames_bindings_dropDeadHidden] at hp
  obtain ⟨⟨b, w⟩, hq, hpq⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  rw [Value.toBC_dropDeadHidden, Value.initLfts_dropDeadHidden]
  exact hfrozen x w hq

/-- Dropping dead hidden shared loans keeps `outer_frozen` in `Γ^Ω` (the drop keeps the folds). -/
theorem Env.OuterFrozen.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env}
    (hfrozen : Env.OuterFrozen Γ Ω) : Env.OuterFrozen Γ Ω.dropDeadHidden := by
  have h := hfrozen.stored.dropDeadHidden
  intro x v hp
  rw [Env.hctx_eq_of_folds (Env.folds_dropDeadHidden Ω)]
  exact h x v hp

/-- Dropping dead hidden shared loans keeps `outer_pinned`: same hidden lifetimes, initial
    lifetimes and anchor pairs. -/
theorem Env.OuterPinned.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env}
    (hpinned : Env.OuterPinned Γ Ω) : Env.OuterPinned Γ Ω.dropDeadHidden := by
  have hP : Env.prot Γ Ω.dropDeadHidden = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by simp only [Env.anchors, Env.folds_dropDeadHidden]
  intro x v hp
  rw [Env.outFrames_bindings_dropDeadHidden] at hp
  obtain ⟨⟨b, w⟩, hq, hpq⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  simp only [Value.initLfts_dropDeadHidden, Env.hidden_dropDeadHidden, hP]
  exact hpinned x w hq

mutual
/-- **The drop of the dead hidden shared loans is the identity on the peeled root** (round m155I,
    `Tests/M155IPeelScratch.lean`; ported in round m160A). -/
theorem Value.peelW_dropDeadHidden_m155I :
    ∀ v : Value, v.dropDeadHidden.peelW_m155I = v.peelW_m155I
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .var _ _
  | .mutLoan .. | .pinnedMutBorrow .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none | .bot none _
  | .cyclicResLoan .. => by
      simp only [Value.dropDeadHidden]
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .virtualMutLoan _ _ c _ _ | .mutBorrow _ _ _ _ _ c
  | .fakeMutLoan _ c | .shrLoan false _ none c | .shrLoan false _ (some _) c
  | .shrLoan true _ _ c | .box c | .ifThenElse _ _ c _ _
  | .bot (some c) _ | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.dropDeadHidden, Value.peelW_m155I, Value.peelW_dropDeadHidden_m155I c]
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.dropDeadHidden, Value.peelW_m155I, Values.peelW_dropDeadHidden_m155I vs]

theorem Values.peelW_dropDeadHidden_m155I :
    ∀ vs : List Value, Values.peelW_m155I (Values.dropDeadHidden vs) = Values.peelW_m155I vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.dropDeadHidden, Values.peelW_m155I, Value.peelW_dropDeadHidden_m155I v,
        Values.peelW_dropDeadHidden_m155I vs]
end

/-- `outer_anchor` (stored form) across the drop of the dead hidden shared loans (round m151D;
    round m160A: no row, the drop is the identity on the peeled roots,
    `Value.peelW_dropDeadHidden_m155I`, and keeps `Γ^Ω`). -/
theorem Env.OuterAnchStoredP_m155I.dropDeadHidden_m151D {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStoredP_m155I Γ Ω) : Env.OuterAnchStoredP_m155I Γ Ω.dropDeadHidden := by
  intro x v hp
  rw [Env.outFrames_bindings_dropDeadHidden] at hp
  obtain ⟨⟨b, w⟩, hq, hpq⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  rw [Env.hctx_eq_of_folds (Env.folds_dropDeadHidden Ω)]
  unfold Value.AnchStoredP_m155I
  rw [Value.peelW_dropDeadHidden_m155I]
  exact h x w hq

/-- `dropDeadHidden` preserves `Env.UpWf`. -/
theorem Env.UpWf.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env} (h : Env.UpWf Γ Ω) :
    Env.UpWf Γ Ω.dropDeadHidden := by
  refine h.congr (Finset.Subset.refl _)
    (fun _ hx => by rw [Env.hidden_dropDeadHidden]; exact hx)
    (fun _ hp => by simp only [Env.anchors, Env.folds_dropDeadHidden] at hp; exact hp)
    (fun x v hb β hβ => ?_)
  rw [Env.bindings_dropDeadHidden, List.mem_map] at hb
  obtain ⟨⟨b₁, v₁⟩, hb₁, heq⟩ := hb
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [Value.toBC_dropDeadHidden] at hβ
  exact ⟨x, v₁, hb₁, hβ⟩

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view (a
    local copy of `Value.lifetimes_variants_set_none_subset_toBC`, `Environment/VariantsValid.lean`,
    which this module does not import). -/
private theorem Value.lifetimes_variants_set_none_subset_toBC_dh {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆
      (Value.variants T n τs vs V).toBC.lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  have hmn : m ≠ n := by
    rintro rfl
    simp at he
  rw [List.getElem_set_ne (Ne.symm hmn)] at he
  simp only [Value.toBC]
  refine BC.Ty.mem_lifetimes_variants.mpr ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩,
    υ, hυ, hx⟩
  rw [List.getElem_set_ne (Ne.symm hmn)]
  exact he

/-- `Env.VariantsValid` from `Env.AllValidLifetimes` and the third conjunct of `hidden_wf` (a local
    copy of `Env.VariantsValid.of_hidden`, `Environment/VariantsValid.lean`). -/
private theorem Env.VariantsValid.of_hidden_dh {Γ : BC.LftCtx} {Ω : Env}
    (hal : Env.AllValidLifetimes Γ Ω)
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) : Env.VariantsValid Γ Ω := by
  intro x v hv P T n τs vs V hvis hr
  have hV : (BC.Ty.variants T τs V).ValidLifetimes (Env.hctx Γ Ω) := ((hal _ hv).read hr).2
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hV ⊢
  intro a ha
  have hlive := hV a (BC.Ty.mem_lifetimes_variants.mpr
    (by
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp ha
      exact ⟨υs, (List.mem_or_eq_of_mem_set hυs).resolve_right (by simp), υ, hυ, hx⟩))
  have hbc := Read.toBC_lifetimes_subset hr hvis
    (Value.lifetimes_variants_set_none_subset_toBC_dh ha)
  rcases Finset.mem_union.mp hlive with h | h
  · exact h
  · have hmem : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨h, hbc⟩
    rw [h3 x v hv] at hmem
    simp at hmem

/-- **The closing step of `Reorg-EndLifetimes`.** One `Reorg-Subtype` that drops every hidden
    shared loan of the empty lifetime. It lands at the *strict* well-formedness mode and leaves
    the BC view untouched, which is what `Env.ReorgInvariant`'s pinned `Ω.toBC = Ω'_r` needs.
    It re-establishes `sim_inv` up to the pins of the dead mutable borrows with a hidden
    initial lifetime that the phase's give-backs left visible (CE-A2-MB,
    `reports/bc3-cea2mb.md`), which `Env.KillCarry.endPinsExitOF` performs. -/
theorem Env.dropDeadHidden_simPending (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhidden : Env.HiddenWf Γ Ω)
    (hfrozen : Env.OuterFrozen Γ Ω) (hanch : Env.OuterAnchStoredP_m155I Γ Ω)
    (hpinned : Env.OuterPinned Γ Ω)
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsV2 D Δ Γ Ω.dropDeadHidden)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω.dropDeadHidden)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (haa : Env.AnchorsAcyclic Ω)
    (hup : Env.UpWf Γ Ω) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariantPending D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC := by
  have hbindings := Env.dropDeadHidden_retargets hwf
  have hh := Env.hidden_dropDeadHidden Ω
  refine ⟨Ω.dropDeadHidden,
    Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_dropDeadHidden Ω).symm)
      (Env.AllValidLifetimes.dropDeadHidden hwf.allLive)
      (Env.VariantsValid.of_hidden_dh (Env.AllValidLifetimes.dropDeadHidden hwf.allLive)
        hhidden.dropDeadHidden.2.2.1)),
    hbindings.simInvariantPending_of_permissiveV hD hwf hdrop hclosed hacyc
      (fun a => by rw [hh]) hhidden.dropDeadHidden hfrozen.dropDeadHidden
      hanch.dropDeadHidden_m151D
      hpinned.dropDeadHidden hpl hfks horc hhidden.2.2.2 hac hvf haa hup.dropDeadHidden,
    Env.toBC_dropDeadHidden Ω⟩

end BorrowCheck.LLBCA

end
