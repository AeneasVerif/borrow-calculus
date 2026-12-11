module

public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Anchors
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

/-!
# `outer_anchor`, the stored form (round m151D, plan item P2)

The conjunct `outer_anchor(Γ, Ω)` of the simulation invariant (field `outerAnch` of
`Env.CoreSimInvariant`, next to `outer_frozen`), designed in round m147D
(`reports/bc3-wD-m147.md`, Checkpoint 1) and corrected in round m148I
(`reports/bc3-wI-m148.md`, Checkpoint 1.3). It continues `outer_frozen` through the fake loan of
a visible activated reserved loan (an *anchor*) of a frame below the current one:
* **OAV** (`Env.OuterAnchViews_m147D`): a mutable borrow at a structural path of the anchor's
  given-back value has a frozen initial lifetime (in `Γ^Ω`);
* **(C1′)** (`Env.OuterAnchChild_m148I`): the anchor's direct child is not a node a rule of
  `DirectReorgEnd` turns into a new given-back value unless that rule's lifetime is frozen.
The third part of m148's conjunct `Env.OuterAnch_m148I`, **(C2)** (`Env.OuterAnchClean_m147D`, no
bare-write site at a structural position), is not stored: it holds at every state with valid
lifetimes and closed cycles, and is needed only inside the End phase.

The stored form is read per outer named root (`Value.AnchStored_m151D`), against the frozen
lifetimes of `Γ^Ω`, and without the pin premise of OAV: on a configuration path every node is a
visible node, the anchor or its fake loan, none of which blocks pinning in a well-formed value
(`Value.VisibleAlong.pinnableAlong`), so dropping the premise does not change the content at a
reachable state; it makes the conjunct depend on the outer roots and the frozen set only, as
`outer_frozen` does (`Env.OuterAnchStored_m151D.of_outFrames_le`). Its two parts give m147's OAV
and m148's (C1′) (`Env.OuterAnchStored_m151D.views`, `.child`).

The definitions of OAV and (C1′) moved here from `Reorg/EndLifetimes/Core/OuterAnchDef.lean`
(they must sit upstream of `Env.CoreSimInvariant`).
-/

namespace BorrowCheck.LLBCA

/-- **OAV** (part `mb` of `outer_anchor`). In a frame below the current one, a mutable borrow at a
    structural path of the given-back value of a visible activated reserved loan, at a position
    pinnable for its initial lifetime `α₀`, has `α₀` frozen in `Γ^Ω` (frozen in `Γ`, or
    frozen-reached). -/
def Env.OuterAnchViews_m147D (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q R : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.VisibleAlong Q →
    Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Ω.PinnablePath α₀ ⟨i, Q ++ .loan :: .loan :: R⟩ →
    (α₀ ∈ Γ.frozen ∨ α₀ ∈ Env.frz Γ Ω)

/-- The direct child `c` of an activated reserved loan is acceptable for the set `S` of frozen
    lifetimes: when `c` is a node that a rule of `DirectReorgEnd` turns into a fake loan or a
    bare given-back value (a mutable loan: `mutBorrowKill` / `pinnedMutBorrowKill` /
    `mutBorrowCyclic`; a virtual mutable loan: `virtualMutLoan`; a reserved loan:
    `resBorrowActivate` / `resBorrowCyclic`; a cyclic reserved loan: `cyclicResBorrowMutReturn`),
    the initial lifetime whose death that rule asks is in `S`; and `c` is not a cyclic mutable
    loan (`cyclicMutBorrow` asks no dead lifetime). -/
def Value.AnchChildOk_m148I (S : Lifetime → Prop) : Value → Prop
  | .mutLoan _ _ α₀ _ _ _ => S α₀
  | .virtualMutLoan α₀ _ _ _ _ => S α₀
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _ => S α₀
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => S β₀
  | .cyclicMutLoan .. => False
  | _ => True

/-- (C1′) Every direct child of a visible outer anchor is acceptable for the frozen lifetimes of
    `Γ^Ω`. -/
def Env.OuterAnchChild_m148I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.VisibleAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
    c.AnchChildOk_m148I (fun α₀ => α₀ ∈ Γ.frozen ∨ α₀ ∈ Env.frz Γ Ω)

/-- The lifetime (C1′) asks of a direct child (`none` for a node that is not loan-like). -/
def Value.anchChildLft_m151D : Value → Option Lifetime
  | .mutLoan _ _ α₀ _ _ _ => some α₀
  | .virtualMutLoan α₀ _ _ _ _ => some α₀
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _ => some α₀
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => some β₀
  | _ => none

/-- `Value.AnchChildOk_m148I` is monotone in the set. -/
theorem Value.anchChildOk_mono_m151D {S S' : Lifetime → Prop} (hS : ∀ a, S a → S' a) :
    ∀ {c : Value}, c.AnchChildOk_m148I S → c.AnchChildOk_m148I S'
  | .mutLoan _ _ α₀ _ _ _, h => hS α₀ h
  | .virtualMutLoan α₀ _ _ _ _, h => hS α₀ h
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _, h => hS α₀ h
  | .cyclicResLoan _ _ _ β₀ _ _ _ _, h => hS β₀ h
  | .cyclicMutLoan .., h => h
  | .lit .., _ | .var .., _ | .tuple .., _ | .mutBorrow .., _ | .cyclicMutBorrow .., _
  | .pinnedMutBorrow .., _ | .fakeMutLoan .., _ | .shrLoan .., _ | .shrBorrow .., _
  | .resBorrow .., _ | .activatedResBorrow .., _ | .cyclicResBorrow .., _
  | .activatedResLoan .., _ | .box .., _ | .adt .., _ | .fnPtr .., _ | .ifThenElse .., _
  | .bot .., _ | .deadMutBorrow .., _ | .deadShrBorrow .., _ | .variants .., _ => trivial

/-! ### The stored form -/

/-- `outer_anchor` (parts OAV and (C1′)) on one binding root, against the set `G` of frozen
    lifetimes; OAV without the pin premise (see the module docstring). -/
structure Value.AnchStored_m151D (G : Finset Lifetime) (root : Value) : Prop where
  /-- (C1′): the direct child of a visible anchor is acceptable for `G`. -/
  child : ∀ (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (c : Value), root.VisibleAlong Q →
    Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) → c.AnchChildOk_m148I (· ∈ G)
  /-- OAV: a mutable borrow at a structural path of a visible anchor's given-back value has its
      initial lifetime in `G`. -/
  mb : ∀ (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ G

/-- **`outer_anchor(Γ, Ω)`, stored form** (parts OAV and (C1′)): every named binding of the frames
    below the current one satisfies `Value.AnchStored_m151D` against the frozen lifetimes of
    `Γ^Ω`. -/
def Env.OuterAnchStored_m151D (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.AnchStored_m151D (Env.hctx Γ Ω).frozen

/-- The per-root form is monotone in the frozen set. -/
theorem Value.AnchStored_m151D.mono {G G' : Finset Lifetime} {root : Value}
    (h : root.AnchStored_m151D G) (hG : G ⊆ G') : root.AnchStored_m151D G' :=
  ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis hr =>
      Value.anchChildOk_mono_m151D (fun _ ha => hG ha) (h.child Q a τ_p₁ τ_c₁ β τ_f c hvis hr),
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm =>
      hG (h.mb Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm)⟩

/-- **The stored conjunct depends on the outer named bindings and the frozen set only** (twin of
    `Env.OuterFrozen.of_outFrames_le`). -/
theorem Env.OuterAnchStored_m151D.of_outFrames_le {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterAnchStored_m151D Γ Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hle : (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω').frozen) :
    Env.OuterAnchStored_m151D Γ' Ω' :=
  fun x root hm => (h x root (hout _ hm)).mono hle

/-- The stored conjunct against an explicit frozen set `K` (as `Env.OuterFramesFrozen` for
    `outer_frozen`): every outer named root satisfies the per-root form against `K`. -/
def Env.OuterAnchAt_m151D (K : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.AnchStored_m151D K

theorem Env.OuterAnchStored_m151D.toAt {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStored_m151D Γ Ω) : Env.OuterAnchAt_m151D (Env.hctx Γ Ω).frozen Ω := h

theorem Env.OuterAnchAt_m151D.toStored {K : Finset Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchAt_m151D K Ω) (hK : K ⊆ (Env.hctx Γ Ω).frozen) :
    Env.OuterAnchStored_m151D Γ Ω :=
  fun x root hm => (h x root hm).mono hK

theorem Env.OuterAnchAt_m151D.of_outFrames {K : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.OuterAnchAt_m151D K Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) :
    Env.OuterAnchAt_m151D K Ω' :=
  fun x root hm => h x root (hout _ hm)

/-- The named bindings of the outer frames, by index (the copy of
    `Env.mem_outFrames_bindings_iff`, which sits downstream). -/
theorem Env.mem_outFrames_bindings_iff_m151D {Ω : Env} {p : Binder × Value} :
    p ∈ Ω.outFrames.bindings ↔
      ∃ i, Ω.curFrame.bindings.length ≤ i ∧ Ω.bindings[i]? = some p := by
  rw [Env.outFrames_bindings, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨Ω.curFrame.bindings.length + j, by omega, ?_⟩
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)]
    simpa using hj
  · rintro ⟨i, hi, hget⟩
    refine ⟨i - Ω.curFrame.bindings.length, ?_⟩
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hi] at hget
    exact hget

/-- The stored conjunct gives m147's OAV (the pin premise is not used). -/
theorem Env.OuterAnchStored_m151D.views {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStored_m151D Γ Ω) : Env.OuterAnchViews_m147D Γ Ω := by
  rintro i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM -
  have hm : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
    Env.mem_outFrames_bindings_iff_m151D.mpr ⟨i, hi, hget⟩
  exact Finset.mem_union.mp ((h x root hm).mb Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w
    hvis hrK hR hrM)

/-- The stored conjunct gives m148's (C1′). -/
theorem Env.OuterAnchStored_m151D.child {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStored_m151D Γ Ω) : Env.OuterAnchChild_m148I Γ Ω := by
  intro i x root Q a τ_p₁ τ_c₁ β τ_f c hi hget hvis hrK
  have hm : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
    Env.mem_outFrames_bindings_iff_m151D.mpr ⟨i, hi, hget⟩
  exact Value.anchChildOk_mono_m151D (fun _ ha => Finset.mem_union.mp ha)
    ((h x root hm).child Q a τ_p₁ τ_c₁ β τ_f c hvis hrK)

/-- The stored conjunct of an environment with held values only depends on the outer frames of
    its base (twin of `Env.OuterFramesFrozen.consAnonList`). -/
theorem Env.outFrames_consAnonList_m151D (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).outFrames = Ω.outFrames := by
  induction held with
  | nil => rfl
  | cons v vs ih => exact ih

/-! ### The framing API (twins of the `Env.OuterFramesFrozen` lemmas) -/

/-- The stored conjunct against the frozen set of its own context (twin of
    `Env.OuterFrozen.stored`). -/
theorem Env.OuterAnchStored_m151D.stored {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStored_m151D Γ Ω) : Env.OuterAnchAt_m151D (Env.hctx Γ Ω).frozen Ω := h

theorem Env.OuterAnchAt_m151D.mono {K K' : Finset Lifetime} {Ω : Env}
    (h : Env.OuterAnchAt_m151D K Ω) (hK : K ⊆ K') : Env.OuterAnchAt_m151D K' Ω :=
  fun x root hm => (h x root hm).mono hK

theorem Env.OuterAnchAt_m151D.withCurFrame {K : Finset Lifetime} {Ω : Env}
    (h : Env.OuterAnchAt_m151D K Ω) (bl : List (Binder × Value)) :
    Env.OuterAnchAt_m151D K (Ω.withCurFrame bl) :=
  h.of_outFrames (fun p hp => by rwa [Env.outFrames_bindings_withCurFrame] at hp)

theorem Env.OuterAnchAt_m151D.update_of_lt {K : Finset Lifetime} {Ω : Env}
    {i : Nat} {v : Value} (h : Env.OuterAnchAt_m151D K Ω)
    (hlt : i < Ω.curFrame.bindings.length) :
    Env.OuterAnchAt_m151D K (Ω.update i v) :=
  h.of_outFrames (fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω i v hlt] at hp)

/-- One binding updated: the new value of a named outer binding must keep the per-root form
    (twin of `Env.OuterFramesFrozen.update`). -/
theorem Env.OuterAnchAt_m151D.update {K : Finset Lifetime} {Ω : Env}
    {i : Nat} {root new : Value} (h : Env.OuterAnchAt_m151D K Ω)
    (hlook : Ω.lookup i = some root)
    (hnew : ∀ x, (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
      (BC.Binder.named x, new) ∈ (Ω.update i new).outFrames.bindings →
      root.AnchStored_m151D K → new.AnchStored_m151D K) :
    Env.OuterAnchAt_m151D K (Ω.update i new) := by
  intro x v hp
  rcases Env.mem_outFrames_bindings_update Ω i new (BC.Binder.named x, v) hp with
    hp' | ⟨hv, w, hmem, hlook'⟩
  · exact h x v hp'
  · have hw : w = root := Option.some.inj (hlook'.symm.trans hlook)
    subst hw
    simp only at hv
    subst hv
    exact hnew x hmem hp (h x w hmem)

theorem Env.OuterAnchAt_m151D.pushAnon {K : Finset Lifetime} {Ω : Env}
    (h : Env.OuterAnchAt_m151D K Ω) (v : Value) :
    Env.OuterAnchAt_m151D K (Ω.pushAnon v) :=
  h.of_outFrames (fun _ hp => hp)

/-- Twin of `Env.OuterFramesFrozen.consAnonList`. -/
theorem Env.OuterAnchAt_m151D.consAnonList {K : Finset Lifetime} {held held' : List Value}
    {Ω Ω' : Env} (h : Env.OuterAnchAt_m151D K (Env.consAnonList held Ω))
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) :
    Env.OuterAnchAt_m151D K (Env.consAnonList held' Ω') :=
  h.of_outFrames (fun q hq => by
    rw [Env.outFrames_consAnonList_m151D] at hq ⊢
    exact hout q hq)

/-- Twin of `Env.OuterFramesFrozen.consAnon_stack`. -/
theorem Env.OuterAnchAt_m151D.consAnon_stack {K : Finset Lifetime} {Ω : Env} {vs : List Value}
    {w : Value} (h : Env.OuterAnchAt_m151D K (Env.consAnonList vs.reverse Ω)) :
    Env.OuterAnchAt_m151D K (Env.consAnon w Ω) := by
  refine h.of_outFrames (fun q hq => ?_)
  rw [Env.outFrames_consAnonList_m151D]
  rwa [show (Env.consAnon w Ω).outFrames = Ω.outFrames from
    Env.outFrames_consAnonList_m151D [w] Ω] at hq

/-! ### The peeled stored form (rounds m155I, m158I, m160A)

The per-root form `Value.AnchStored_m151D` reads its configurations along `Value.StructAlong`,
which stops at a shared loan and at a conditional, and its direct child without looking below
them. Three producers peel such a layer off an outer root (the drop of the dead hidden shared
loans, the strict view of the layout restoration, the switch expansion) and one inserts it (the
hidden shared-loan wrapper of a shared reborrow): the per-root form is not inductive across them
(`reports/bc3-wI-m155.md`, Checkpoint 2). The stored conjunct reads the same per-root form on the
root with every shared-loan and conditional layer peeled, at every position
(`Value.peelW_m155I`); it gives the unpeeled form back (`Value.AnchStoredP_m155I.toStored`,
`Environment/OuterAnchPeel.lean`). The peel does not see through other layers (a fake loan, a
bottom value, an activated node): the conjunct relies on no producer placing such a layer at a
configuration position of an outer root (`reports/bc3-wI-m158.md`, Checkpoint 3). -/

mutual
/-- Peel every shared-loan and conditional layer, at every position. -/
noncomputable def Value.peelW_m155I : Value → Value
  | .var name v => .var name v.peelW_m155I
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v => .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v.peelW_m155I
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v.peelW_m155I
  | .cyclicResLoan vis ℓ Α_c β₀ β f ts v => .cyclicResLoan vis ℓ Α_c β₀ β f ts v.peelW_m155I
  | .tuple vs => .tuple (Values.peelW_m155I vs)
  | .mutBorrow ℓ α₀ α p₀ p v => .mutBorrow ℓ α₀ α p₀ p v.peelW_m155I
  | .virtualMutLoan α₀ α v f ts => .virtualMutLoan α₀ α v.peelW_m155I f ts
  | .fakeMutLoan α v => .fakeMutLoan α v.peelW_m155I
  | .shrLoan _ _ _ v => v.peelW_m155I
  | .ifThenElse _ _ v _ _ => v.peelW_m155I
  | .resLoan rsv ℓ α₀ α p v vis β₀ β f ts =>
      .resLoan rsv ℓ α₀ α p v.peelW_m155I vis β₀ β f ts
  | .activatedResLoan α p c β f v => .activatedResLoan α p c β f v.peelW_m155I
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f v.peelW_m155I
  | .box v => .box v.peelW_m155I
  | .adt T n cons αs ts vs ηs ζ φ => .adt T n cons αs ts (Values.peelW_m155I vs) ηs ζ φ
  | .variants T n ts vs V => .variants T n ts (Values.peelW_m155I vs) V
  | .bot (some v) τ => .bot (some v.peelW_m155I) τ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v.peelW_m155I)
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some v.peelW_m155I)
  | v => v

/-- `Value.peelW_m155I` on a list of values. -/
noncomputable def Values.peelW_m155I : List Value → List Value
  | [] => []
  | v :: vs => v.peelW_m155I :: Values.peelW_m155I vs
end

/-- **The stored per-root form of `outer_anchor`**: the unpeeled per-root form on the peeled
    root. -/
def Value.AnchStoredP_m155I (G : Finset Lifetime) (root : Value) : Prop :=
  root.peelW_m155I.AnchStored_m151D G

theorem Value.AnchStoredP_m155I.mono {G G' : Finset Lifetime} {root : Value}
    (h : root.AnchStoredP_m155I G) (hG : G ⊆ G') : root.AnchStoredP_m155I G' :=
  Value.AnchStored_m151D.mono h hG

/-- **`outer_anchor(Γ, Ω)`, stored form** (field `outerAnch` of `Env.CoreSimInvariant`): every
    named binding of the frames below the current one satisfies the peeled per-root form against
    the frozen lifetimes of `Γ^Ω`. -/
def Env.OuterAnchStoredP_m155I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.AnchStoredP_m155I (Env.hctx Γ Ω).frozen

/-- One root rewritten: the peeled per-root form is kept against every `G` containing the BC
    view and the initial lifetimes of the target (what a producer rewriting an outer root owes;
    generic in `G`, so that the stored conjunct and the per-depth carry read the same fact). -/
def Value.AnchStep_m155I (v v' : Value) : Prop :=
  ∀ G : Finset Lifetime, v'.toBC.lifetimes ∪ v'.initLfts ⊆ G →
    v.AnchStoredP_m155I G → v'.AnchStoredP_m155I G

theorem Value.AnchStep_m155I.refl (v : Value) : v.AnchStep_m155I v := fun _ _ h => h

/-- The stored conjunct depends on the outer named bindings and the frozen set only. -/
theorem Env.OuterAnchStoredP_m155I.of_outFrames_le {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterAnchStoredP_m155I Γ Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hle : (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω').frozen) :
    Env.OuterAnchStoredP_m155I Γ' Ω' :=
  fun x root hm => (h x root (hout _ hm)).mono hle

/-- The stored conjunct against an explicit frozen set `K`. -/
def Env.OuterAnchAtP_m160A (K : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.AnchStoredP_m155I K

theorem Env.OuterAnchStoredP_m155I.stored {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStoredP_m155I Γ Ω) : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen Ω := h

theorem Env.OuterAnchAtP_m160A.toStored {K : Finset Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchAtP_m160A K Ω) (hK : K ⊆ (Env.hctx Γ Ω).frozen) :
    Env.OuterAnchStoredP_m155I Γ Ω :=
  fun x root hm => (h x root hm).mono hK

theorem Env.OuterAnchAtP_m160A.of_outFrames {K : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.OuterAnchAtP_m160A K Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) :
    Env.OuterAnchAtP_m160A K Ω' :=
  fun x root hm => h x root (hout _ hm)

theorem Env.OuterAnchAtP_m160A.mono {K K' : Finset Lifetime} {Ω : Env}
    (h : Env.OuterAnchAtP_m160A K Ω) (hK : K ⊆ K') : Env.OuterAnchAtP_m160A K' Ω :=
  fun x root hm => (h x root hm).mono hK

theorem Env.OuterAnchAtP_m160A.withCurFrame {K : Finset Lifetime} {Ω : Env}
    (h : Env.OuterAnchAtP_m160A K Ω) (bl : List (Binder × Value)) :
    Env.OuterAnchAtP_m160A K (Ω.withCurFrame bl) :=
  h.of_outFrames (fun p hp => by rwa [Env.outFrames_bindings_withCurFrame] at hp)

theorem Env.OuterAnchAtP_m160A.update_of_lt {K : Finset Lifetime} {Ω : Env}
    {i : Nat} {v : Value} (h : Env.OuterAnchAtP_m160A K Ω)
    (hlt : i < Ω.curFrame.bindings.length) :
    Env.OuterAnchAtP_m160A K (Ω.update i v) :=
  h.of_outFrames (fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω i v hlt] at hp)

/-- One binding updated: the new value of a named outer binding must keep the peeled per-root
    form. -/
theorem Env.OuterAnchAtP_m160A.update {K : Finset Lifetime} {Ω : Env}
    {i : Nat} {root new : Value} (h : Env.OuterAnchAtP_m160A K Ω)
    (hlook : Ω.lookup i = some root)
    (hnew : ∀ x, (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
      (BC.Binder.named x, new) ∈ (Ω.update i new).outFrames.bindings →
      root.AnchStoredP_m155I K → new.AnchStoredP_m155I K) :
    Env.OuterAnchAtP_m160A K (Ω.update i new) := by
  intro x v hp
  rcases Env.mem_outFrames_bindings_update Ω i new (BC.Binder.named x, v) hp with
    hp' | ⟨hv, w, hmem, hlook'⟩
  · exact h x v hp'
  · have hw : w = root := Option.some.inj (hlook'.symm.trans hlook)
    subst hw
    simp only at hv
    subst hv
    exact hnew x hmem hp (h x w hmem)

theorem Env.OuterAnchAtP_m160A.pushAnon {K : Finset Lifetime} {Ω : Env}
    (h : Env.OuterAnchAtP_m160A K Ω) (v : Value) :
    Env.OuterAnchAtP_m160A K (Ω.pushAnon v) :=
  h.of_outFrames (fun _ hp => hp)

theorem Env.OuterAnchAtP_m160A.consAnonList {K : Finset Lifetime} {held held' : List Value}
    {Ω Ω' : Env} (h : Env.OuterAnchAtP_m160A K (Env.consAnonList held Ω))
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) :
    Env.OuterAnchAtP_m160A K (Env.consAnonList held' Ω') :=
  h.of_outFrames (fun q hq => by
    rw [Env.outFrames_consAnonList_m151D] at hq ⊢
    exact hout q hq)

theorem Env.OuterAnchAtP_m160A.consAnon_stack {K : Finset Lifetime} {Ω : Env} {vs : List Value}
    {w : Value} (h : Env.OuterAnchAtP_m160A K (Env.consAnonList vs.reverse Ω)) :
    Env.OuterAnchAtP_m160A K (Env.consAnon w Ω) := by
  refine h.of_outFrames (fun q hq => ?_)
  rw [Env.outFrames_consAnonList_m151D]
  rwa [show (Env.consAnon w Ω).outFrames = Ω.outFrames from
    Env.outFrames_consAnonList_m151D [w] Ω] at hq

end BorrowCheck.LLBCA

end
