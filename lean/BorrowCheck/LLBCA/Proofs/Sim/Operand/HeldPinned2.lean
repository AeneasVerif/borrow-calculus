module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Typing.InvisibleBorrows

/-!
# `HeldPinned2` (P33) along the held stack

Proof-side. Clause 2 of `Env.HeldPinned` (design v16 §6.5, P33, `Env.HeldPinned2`): a mutable
borrow of a held value, at a position pinnable for its initial lifetime once the value is named,
has that lifetime protected when it is hidden. As for `Env.AnonPinnedAbove`, it is carried
positionally through the operand evaluation (`Env.AnonPinned2Above`, `Env.AnonPinned2Step`).
The moved values get it from L7.2 of the source (`Env.pinned2In_moveOut`), copies and literals
hold no mutable borrow, and packing keeps it field by field.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open UnfoldedClean in
/-- A value with a visible child does not block pinning, when its constructor applications carry
    no hidden lifetime (`UnfoldedClean.Root`). -/
theorem Value.not_pinBlocks_of_visibleChildAt {v c : Value} {e : PathElem}
    (hc : v.visibleChildAt e = some c) (hroot : UnfoldedClean.Root v) (H : Lifetime → Prop) :
    ¬ v.PinBlocks H := by
  cases v with
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.visibleChildAt, Value.pinBlocks_resLoan]
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons
      · cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hc
      · obtain ⟨rfl, -⟩ := hroot T n αs τs vs ηs ζ φ rfl
        simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan
    | box | bot | fnPtr | ifThenElse | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.visibleChildAt, Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- A visible position is pinnable for every set of lifetimes, in a value whose constructor
    applications carry no hidden lifetime. -/
theorem Value.VisibleAlong.pinnableAlong {H : Lifetime → Prop} :
    ∀ {v : Value} {P : PathElems}, v.VisibleAlong P → v.UnfoldedClean → v.PinnableAlong H P
  | _, [], _, _ => fun P₁ e P₂ _ hP _ => by simp at hP
  | v, e :: P, hv, hcl => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      intro P₁ e' P₂ w hP hw
      cases P₁ with
      | nil =>
          rw [Read.det hw (.base rfl rfl)]
          exact Value.not_pinBlocks_of_visibleChildAt hc (UnfoldedClean.root hcl) H
      | cons e₁ P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨d, hd, hwd⟩ := Read.cons_iff.mp hw
          have hcd : d = c := Option.some.inj (hd.symm.trans (Value.childAt_of_visibleChildAt hc))
          subst hcd
          exact Value.VisibleAlong.pinnableAlong hcv (UnfoldedClean.child hcl hd) P₁' e' P₂ w hP hwd

/-- A path through a value `v` read at `Q` in `root` is pinnable when `Q` is and the rest is
    pinnable in `v`. -/
theorem Value.PinnableAlong.append {H : Lifetime → Prop} {root v : Value} {Q P : PathElems}
    (h₁ : root.PinnableAlong H Q) (hr : Read root Q v) (h₂ : v.PinnableAlong H P) :
    root.PinnableAlong H (Q ++ P) := by
  intro P₁ e P₂ u hP hu
  rcases List.append_eq_append_iff.mp hP with ⟨a', rfl, h2⟩ | ⟨c', h1, h2⟩
  · obtain ⟨v', hv', hu'⟩ := Read.split hu
    rw [Read.det hv' hr] at hu'
    exact h₂ a' e P₂ u h2 hu'
  · cases c' with
    | nil =>
        simp only [List.append_nil] at h1
        subst h1
        rw [Read.det hu hr]
        exact h₂ [] e P₂ v (by simpa using h2.symm) (.base rfl rfl)
    | cons c₀ c'' =>
        exact h₁ P₁ c₀ c'' u h1 hu

/-- A child of a pinnable path is pinnable below the child. -/
theorem Value.PinnableAlong.cons_inv {H : Lifetime → Prop} {v c : Value} {e : PathElem}
    {P : PathElems} (h : v.PinnableAlong H (e :: P)) (hc : v.childAt e = some c) :
    c.PinnableAlong H P :=
  fun P₁ e' P₂ u hP hu => h (e :: P₁) e' P₂ u (by rw [hP]; rfl)
    (Read.cons_iff.mpr ⟨c, hc, hu⟩)

/-- Clause 2 of `hidden_pinned` for a value `v` of the environment `E` (P33 when `v` is held):
    every mutable borrow of `v` at a position pinnable for its hidden initial lifetime, once `v`
    is named, has it protected. -/
def Value.Pinned2In (Γ : BC.LftCtx) (E : Env) (v : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    v.PinnableAlong (fun η => η = α₀ ∨ η ∈ E.chain α₀) P → α₀ ∈ E.hidden → α₀ ∈ Env.prot Γ E

theorem Env.heldPinned2_iff {Γ : BC.LftCtx} {held : List Value} {Ω : Env} :
    Env.HeldPinned2 Γ held Ω ↔ ∀ v ∈ held, Value.Pinned2In Γ (Env.consAnonList held Ω) v :=
  Iff.rfl

/-- `Value.Pinned2In` only reads the hidden lifetimes and anchor pairs of the environment, up to
    permutation. -/
theorem Value.Pinned2In.congr {Γ : BC.LftCtx} {E E' : Env} {v : Value} (h : v.Pinned2In Γ E)
    (hh : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (ha : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors) :
    v.Pinned2In Γ E' := by
  intro P ℓ α₀ α τ_p_0 τ_p w hr hpin hα
  rw [Env.prot_congr_perm (Ω := E') (Ω' := E) rfl ha]
  rw [Env.chain_congr_perm (Ω := E') (Ω' := E) hh ha] at hpin
  exact h P ℓ α₀ α τ_p_0 τ_p w hr hpin ((hh α₀).mp hα)

/-- A value without mutable borrow satisfies clause 2 vacuously. -/
theorem Value.Pinned2In.of_noMB {Γ : BC.LftCtx} {E : Env} {v : Value}
    (h : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    v.Pinned2In Γ E :=
  fun P ℓ α₀ α τ_p_0 τ_p w hr => (h P ℓ α₀ α τ_p_0 τ_p w hr).elim

/-- A value whose children all satisfy clause 2 and that is not itself a blocking node or a
    mutable borrow satisfies it (tuples and constructor applications). -/
theorem Value.Pinned2In.of_children {Γ : BC.LftCtx} {E : Env} {v : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hch : ∀ e c, v.childAt e = some c → c.Pinned2In Γ E) : v.Pinned2In Γ E := by
  intro P ℓ α₀ α τ_p_0 τ_p w hr hpin hα
  cases P with
  | nil => exact (hroot _ _ _ _ _ _ (Read.det (.base rfl rfl) hr)).elim
  | cons e P =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hch e c hc P ℓ α₀ α τ_p_0 τ_p w hrc (hpin.cons_inv hc) hα

/-- **A value moved out of a visible path of a named binding** satisfies clause 2 in the target:
    its pinnable borrows were pinnable borrows of the source (the visible path does not block),
    protected by L7.2 of the source. -/
theorem Env.pinned2In_moveOut {Γ : BC.LftCtx} {E E₂ : Env} {π : Path} {v nt : Value}
    (hp2 : Env.HiddenPinned2 Γ E) (hr : EnvRead E π v) (hvis : E.VisiblePath π)
    (hcl : ∀ x root, E.bindings[π.pos]? = some (.named x, root) → root.UnfoldedClean)
    (hh : ∀ a, a ∈ (Env.consAnon nt E₂).hidden ↔ a ∈ E.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon nt E₂).anchors ↔ p ∈ E.anchors) :
    v.Pinned2In Γ (Env.consAnon nt E₂) := by
  refine Value.Pinned2In.congr (E := E) ?_ hh ha
  intro P ℓ α₀ α τ_p_0 τ_p w hrv hpin hα
  obtain ⟨x, root, hget, hva⟩ := hvis
  obtain ⟨hl, hrd⟩ := hr
  have hl' : E.lookup π.pos = some root := by simp [Env.lookup, hget]
  rw [Option.some.inj (hl.symm.trans hl')] at hrd
  exact hp2 ⟨π.pos, π.projs ++ P⟩ ℓ α₀ α τ_p_0 τ_p w (.base hl' (Read.append hrd hrv))
    ⟨x, root, hget, (hva.pinnableAlong (hcl x root hget)).append hrd hpin⟩ hα

/-- Clause 2 of `hidden_pinned` for the bindings above the bottom `N` ones, all anonymous: the
    held prefix of an operand evaluation, positionally (as `Env.AnonPinnedAbove`). -/
def Env.AnonPinned2Above (Γ : BC.LftCtx) (N : Nat) (E : Env) : Prop :=
  ∀ i, i + N < E.bindings.length →
    ∃ v, E.bindings[i]? = some (BC.Binder.anon, v) ∧ v.Pinned2In Γ E

/-- One step of the held stack keeps clause 2 of the held values above every depth. -/
def Env.AnonPinned2Step (Γ : BC.LftCtx) (E E' : Env) : Prop :=
  ∀ N, Env.AnonPinned2Above Γ N E → Env.AnonPinned2Above Γ N E'

theorem Env.AnonPinned2Above.of_heldPinned2 {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldPinned2 Γ held Ω) :
    Env.AnonPinned2Above Γ Ω.bindings.length (Env.consAnonList held Ω) := by
  intro i hi
  simp only [Env.bindings_consAnonList, List.length_append, List.length_map] at hi
  have hih : i < held.length := by omega
  exact ⟨held[i], Env.consAnonList_bindings_getElem?_lt hih, h _ (List.getElem_mem hih)⟩

theorem Env.AnonPinned2Above.heldPinned2 {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.AnonPinned2Above Γ Ω.bindings.length (Env.consAnonList held Ω)) :
    Env.HeldPinned2 Γ held Ω := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨w, hw, hpin⟩ := h i (by simp [Env.bindings_consAnonList]; omega)
  rw [Env.consAnonList_bindings_getElem?_lt hi] at hw
  cases hw
  exact hpin

/-- Pushing a value satisfying clause 2 on an environment whose anonymous bindings are kept, with
    the same hidden lifetimes and anchor pairs. -/
theorem Env.AnonPinned2Above.push {Γ : BC.LftCtx} {N : Nat} {E E₂ : Env} {v : Value}
    (h : Env.AnonPinned2Above Γ N E) (hlen : E₂.bindings.length = E.bindings.length)
    (hanon : ∀ (i : Nat) (w : Value), E.bindings[i]? = some (BC.Binder.anon, w) →
      E₂.bindings[i]? = some (BC.Binder.anon, w))
    (hh : ∀ a, a ∈ (Env.consAnon v E₂).hidden ↔ a ∈ E.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v E₂).anchors ↔ p ∈ E.anchors)
    (hv : v.Pinned2In Γ (Env.consAnon v E₂)) : Env.AnonPinned2Above Γ N (Env.consAnon v E₂) := by
  intro i hi
  simp only [Env.bindings_consAnon, List.length_cons] at hi
  cases i with
  | zero => exact ⟨v, rfl, hv⟩
  | succ i =>
      obtain ⟨w, hw, hpin⟩ := h i (by omega)
      exact ⟨w, by simpa [Env.bindings_consAnon] using hanon i w hw, hpin.congr hh ha⟩

/-- Pushing a value without hidden lifetime that satisfies clause 2. -/
theorem Env.AnonPinned2Above.push_same {Γ : BC.LftCtx} {N : Nat} {E : Env} {v : Value}
    (h : Env.AnonPinned2Above Γ N E) (hhid : v.hidden = [])
    (hv : v.Pinned2In Γ (Env.consAnon v E)) : Env.AnonPinned2Above Γ N (Env.consAnon v E) := by
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_consAnon_of_hidden_nil E hhid
  exact h.push rfl (fun _ _ hi => hi) (fun a => by rw [hh]) (fun p => by rw [ha]) hv

/-- Packing the top held values into one value whose children are among them (a tuple or a
    constructor application), with the same hidden lifetimes and anchor pairs. -/
theorem Env.AnonPinned2Above.pack {Γ : BC.LftCtx} {N : Nat} {Ω : Env} {vals : List Value}
    {w : Value} (h : Env.AnonPinned2Above Γ N (Env.consAnonList vals.reverse Ω))
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p u, w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p u)
    (hch : ∀ e c, w.childAt e = some c → c ∈ vals)
    (hh : ∀ a, a ∈ (Env.consAnon w Ω).hidden ↔ a ∈ (Env.consAnonList vals.reverse Ω).hidden)
    (ha : ∀ p, p ∈ (Env.consAnon w Ω).anchors ↔ p ∈ (Env.consAnonList vals.reverse Ω).anchors) :
    Env.AnonPinned2Above Γ N (Env.consAnon w Ω) := by
  have hlenE : (Env.consAnonList vals.reverse Ω).bindings.length =
      vals.length + Ω.bindings.length := by
    simp [Env.bindings_consAnonList]
  intro i hi
  simp only [Env.bindings_consAnon, List.length_cons] at hi
  cases i with
  | zero =>
      refine ⟨w, rfl, Value.Pinned2In.of_children hroot fun e c hc => ?_⟩
      obtain ⟨j, hj, hju⟩ := List.getElem_of_mem (List.mem_reverse.mpr (hch e c hc))
      obtain ⟨u', hu', hpin⟩ := h j (by rw [hlenE]; simp only [List.length_reverse] at hj; omega)
      rw [Env.consAnonList_bindings_getElem?_lt hj] at hu'
      cases hu'
      rw [← hju]
      exact hpin.congr hh ha
  | succ i =>
      obtain ⟨u, hu, hpin⟩ := h (i + vals.reverse.length) (by
        rw [hlenE, List.length_reverse]; omega)
      rw [Env.consAnonList_bindings_getElem?_add] at hu
      exact ⟨u, by simpa [Env.bindings_consAnon] using hu, hpin.congr hh ha⟩

/-- A mutable borrow with a non-hidden initial lifetime whose current satisfies clause 2 does too
    (a fresh mutable borrow, `Rv-MutableBorrow`). -/
theorem Value.Pinned2In.mutBorrow {Γ : BC.LftCtx} {E : Env} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value} (hα₀ : α₀ ∉ E.hidden)
    (hc : v_c.Pinned2In Γ E) : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).Pinned2In Γ E := by
  intro P ℓ' α₀' α' τ₀' τ' w hr hpin hα
  cases P with
  | nil =>
      cases Read.det (.base rfl rfl) hr
      exact (hα₀ hα).elim
  | cons e P =>
      obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hce
      | deref => ?_
      simp [Value.childAt] at hce
      subst hce
      exact hc P ℓ' α₀' α' τ₀' τ' w hrc (hpin.cons_inv rfl) hα

/-- A suffix of a pinnable path, read below its prefix, is pinnable. -/
theorem Value.PinnableAlong.drop {H : Lifetime → Prop} {root u : Value} {Q P : PathElems}
    (h : root.PinnableAlong H (Q ++ P)) (hr : Read root Q u) : u.PinnableAlong H P :=
  fun P₁ e P₂ w hP hw => h (Q ++ P₁) e P₂ w (by rw [hP, List.append_assoc]) (Read.append hr hw)

/-- **L7.2 across the write of a held value into a named place, followed by the push of the
    overwritten value** (Eval-Assign): the borrows of the written value are covered by clause 2
    of the held value (P33), the others by L7.2 of the source. -/
theorem Env.HiddenPinned2.writeHeld {Γ : BC.LftCtx} {X Ω'' : Env} {π : Path} {nt v : Value}
    (h : Env.HiddenPinned2 Γ (Env.consAnon nt X)) (hnt : nt.Pinned2In Γ (Env.consAnon nt X))
    (hw : EnvWrite X π nt Ω'')
    (hh : ∀ a, a ∈ (Env.consAnon v Ω'').hidden ↔ a ∈ (Env.consAnon nt X).hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω'').anchors ↔ p ∈ (Env.consAnon nt X).anchors) :
    Env.HiddenPinned2 Γ (Env.consAnon v Ω'') := by
  obtain ⟨a, Q⟩ := π
  rintro ⟨pos, P⟩ ℓ α₀ α τ_p_0 τ_p w hrE ⟨x, root, hb, hal⟩ hα
  rw [Env.prot_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Env.consAnon nt X) rfl ha]
  rw [Env.chain_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Env.consAnon nt X) hh ha] at hal
  have hα' := (hh α₀).mp hα
  cases pos with
  | zero => simp at hb
  | succ k =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hlk : Ω''.lookup k = some root := by simp [Env.lookup, hb]
  have hrd : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    obtain ⟨hl, hrd⟩ := hrE
    have hlk' : (Env.consAnon v Ω'').lookup (k + 1) = some root := by simp [Env.lookup, hb]
    rw [Option.some.inj (hl.symm.trans hlk')] at hrd
    exact hrd
  have hr'' : EnvRead Ω'' ⟨k, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlk hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : X.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hbS : (Env.consAnon nt X).bindings[k + 1]? = some (.named x, root₀) := by simpa using hb₀
  have hlS : (Env.consAnon nt X).lookup (k + 1) = some root₀ := by simp [Env.lookup, hb₀]
  rcases EnvWrite.read_cases hw hr'' with ⟨hd, hr₀⟩ | ⟨S, hS, hrS⟩ | ⟨S', hS', hne, old', hold, hW⟩
  · have hrd₀ : Read root₀ P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      obtain ⟨hl', hrd₀⟩ := hr₀
      rw [Option.some.inj (hl'.symm.trans hl₀)] at hrd₀
      exact hrd₀
    refine h ⟨k + 1, P⟩ ℓ α₀ α τ_p_0 τ_p w (.base hlS hrd₀) ⟨x, root₀, hbS, ?_⟩ hα'
    refine hw.pinnableAlong_off hlk hl₀ ?_ hrd hal
    intro S hk hP
    subst hk hP
    exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
  · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS
    subst hk hP
    have hnt' : Read root Q nt := by
      obtain ⟨hl', hrd''⟩ := EnvWrite.read_written hw
      rw [hlk] at hl'
      cases hl'
      exact hrd''
    exact hnt S ℓ α₀ α τ_p_0 τ_p w hrS (Value.PinnableAlong.drop hal hnt') hα'
  · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
    have hrd₀ : Read root₀ P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₁) := by
      obtain ⟨hl', hrd₀⟩ := hold
      rw [Option.some.inj (hl'.symm.trans hl₀)] at hrd₀
      exact hrd₀
    refine h ⟨k + 1, P⟩ ℓ α₀ α τ_p_0 τ_p w₁ (.base hlS hrd₀) ⟨x, root₀, hbS, ?_⟩ hα'
    refine hw.pinnableAlong_off hlk hl₀ ?_ hrd hal
    intro S hk hP
    obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
    have := congrArg List.length h2
    have hP' : P = Q ++ S := hP
    rw [hP'] at this
    simp at this

/-- Environments with the same folds up to permutation have the same hidden lifetimes and anchor
    pairs, as sets. -/
theorem Env.hidden_anchors_iff_of_folds_perm {E E' : Env} (h : E'.folds.Perm E.folds) :
    (∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) ∧ (∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors) :=
  ⟨fun a => by rw [Env.hidden_eq_folds, Env.hidden_eq_folds]; exact (h.flatMap_right _).mem_iff,
    fun p => (h.flatMap_right foldAnchors).mem_iff⟩

/-- **L7.2 after Eval-Assign** (the write of the held value `v_rv` at `P` of binding `i`, and the
    push of the overwritten `v_dest`), from L7.2 of the source and clause 2 of the held value. -/
theorem Env.HiddenPinned2.assign {Γ : BC.LftCtx} {Ω₁ : Env} {i : Nat} {root out v_rv v_dest : Value}
    {P : PathElems} (h : Env.HiddenPinned2 Γ (Env.consAnon v_rv Ω₁))
    (hheld : Env.HeldPinned2 Γ [v_rv] Ω₁) (hl : Ω₁.lookup i = some root) (hr : Read root P v_dest)
    (hw : Write root P v_rv out) :
    Env.HiddenPinned2 Γ (Env.consAnon v_dest (Ω₁.update i out)) := by
  have hperm : (Env.consAnon v_dest (Ω₁.update i out)).folds.Perm
      (Env.consAnon v_rv Ω₁).folds := by
    rw [Env.folds_consAnon, Env.folds_consAnon]
    exact Env.folds_swap_perm hl hr hw
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_iff_of_folds_perm hperm
  exact h.writeHeld (hheld v_rv (List.mem_singleton_self _))
    (EnvWrite.base (π := ⟨i, P⟩) hl hw rfl) hh ha

/-! ### View-pinnability twins (`Value.Pinned2VIn`, `Env.HeldHiddenPinned2V`, `Env.CurHiddenPinned2V`) -/

def Value.Pinned2VIn (Γ : BC.LftCtx) (E : Env) (v : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    v.PinnableAlong (fun η => η = a ∨ η ∈ E.chain a) P → a ∈ E.hidden → a ∈ Env.prot Γ E

theorem Env.heldHiddenPinned2V_iff {Γ : BC.LftCtx} {held : List Value} {Ω : Env} :
    Env.HeldHiddenPinned2V Γ held Ω ↔ ∀ v ∈ held, Value.Pinned2VIn Γ (Env.consAnonList held Ω) v :=
  Iff.rfl

theorem Value.Pinned2VIn.congr {Γ : BC.LftCtx} {E E' : Env} {v : Value} (h : v.Pinned2VIn Γ E)
    (hh : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (ha : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors) :
    v.Pinned2VIn Γ E' := by
  intro P ℓ α₀ a τ_p_0 τ_p w hr hpin hα
  rw [Env.prot_congr_perm (Ω := E') (Ω' := E) rfl ha]
  rw [Env.chain_congr_perm (Ω := E') (Ω' := E) hh ha] at hpin
  exact h P ℓ α₀ a τ_p_0 τ_p w hr hpin ((hh a).mp hα)

theorem Value.Pinned2VIn.of_noMB {Γ : BC.LftCtx} {E : Env} {v : Value}
    (h : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    v.Pinned2VIn Γ E :=
  fun P ℓ α₀ a τ_p_0 τ_p w hr => (h P ℓ α₀ (some a) τ_p_0 τ_p w hr).elim

theorem Value.Pinned2VIn.of_children {Γ : BC.LftCtx} {E : Env} {v : Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hch : ∀ e c, v.childAt e = some c → c.Pinned2VIn Γ E) : v.Pinned2VIn Γ E := by
  intro P ℓ α₀ a τ_p_0 τ_p w hr hpin hα
  cases P with
  | nil => exact (hroot _ _ _ _ _ _ (Read.det (.base rfl rfl) hr)).elim
  | cons e P =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hch e c hc P ℓ α₀ a τ_p_0 τ_p w hrc (hpin.cons_inv hc) hα

theorem Value.Pinned2VIn.mutBorrow {Γ : BC.LftCtx} {E : Env} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hα : ∀ a, α = some a → a ∉ E.hidden) (hc : v_c.Pinned2VIn Γ E) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).Pinned2VIn Γ E := by
  intro P ℓ' α₀' a' τ₀' τ' w hr hpin ha'
  cases P with
  | nil =>
      cases Read.det (.base rfl rfl) hr
      exact (hα a' rfl ha').elim
  | cons e P =>
      obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hce
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hc P ℓ' α₀' a' τ₀' τ' w hrc (hpin.cons_inv rfl) ha'

theorem Env.pinned2VIn_moveOut {Γ : BC.LftCtx} {E E₂ : Env} {π : Path} {v nt : Value}
    (hp2V : Env.CurHiddenPinned2V Γ E) (hr : EnvRead E π v) (hvis : E.VisiblePath π)
    (hcur : ¬ E.OutsideCurFrame π)
    (hcl : ∀ x root, E.bindings[π.pos]? = some (.named x, root) → root.UnfoldedClean)
    (hh : ∀ a, a ∈ (Env.consAnon nt E₂).hidden ↔ a ∈ E.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon nt E₂).anchors ↔ p ∈ E.anchors) :
    v.Pinned2VIn Γ (Env.consAnon nt E₂) := by
  refine Value.Pinned2VIn.congr (E := E) ?_ hh ha
  intro P ℓ α₀ a τ_p_0 τ_p w hrv hpin ha'
  obtain ⟨x, root, hget, hva⟩ := hvis
  obtain ⟨hl, hrd⟩ := hr
  have hl' : E.lookup π.pos = some root := by simp [Env.lookup, hget]
  rw [Option.some.inj (hl.symm.trans hl')] at hrd
  exact hp2V ⟨π.pos, π.projs ++ P⟩ ℓ α₀ a τ_p_0 τ_p w (.base hl' (Read.append hrd hrv))
    hcur ⟨x, root, hget, (hva.pinnableAlong (hcl x root hget)).append hrd hpin⟩ ha'

theorem Env.HeldHiddenPinned2V.pack {Γ : BC.LftCtx} {held vals : List Value} {Ω : Env}
    {w : Value} (h : Env.HeldHiddenPinned2V Γ (vals.reverse ++ held) Ω)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p u, w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p u)
    (hch : ∀ e c, w.childAt e = some c → c ∈ vals)
    (hh : ∀ a, a ∈ (Env.consAnonList (w :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList (vals.reverse ++ held) Ω).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList (w :: held) Ω).anchors ↔
      p ∈ (Env.consAnonList (vals.reverse ++ held) Ω).anchors) :
    Env.HeldHiddenPinned2V Γ (w :: held) Ω := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu'
  · refine Value.Pinned2VIn.of_children hroot fun e c hc => ?_
    exact Value.Pinned2VIn.congr
      (h c (List.mem_append_left _ (List.mem_reverse.mpr (hch e c hc)))) hh ha
  · exact Value.Pinned2VIn.congr (h u (List.mem_append_right _ hu')) hh ha

theorem Env.CurHiddenPinned2V.writeHeld {Γ : BC.LftCtx} {X Ω'' : Env} {π : Path} {nt v : Value}
    (h : Env.CurHiddenPinned2V Γ (Env.consAnon nt X)) (hnt : nt.Pinned2VIn Γ (Env.consAnon nt X))
    (hw : EnvWrite X π nt Ω'')
    (hh : ∀ a, a ∈ (Env.consAnon v Ω'').hidden ↔ a ∈ (Env.consAnon nt X).hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω'').anchors ↔ p ∈ (Env.consAnon nt X).anchors) :
    Env.CurHiddenPinned2V Γ (Env.consAnon v Ω'') := by
  obtain ⟨a, Q⟩ := π
  rintro ⟨pos, P⟩ ℓ α₀ b τ_p_0 τ_p w hrE hcur ⟨x, root, hb, hal⟩ hbH
  rw [Env.prot_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Env.consAnon nt X) rfl ha]
  rw [Env.chain_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Env.consAnon nt X) hh ha] at hal
  have hbH' := (hh b).mp hbH
  cases pos with
  | zero => simp at hb
  | succ k =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hcurS : ¬ (Env.consAnon nt X).OutsideCurFrame ⟨k + 1, P⟩ := by
    intro hout
    apply hcur
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
      hw.curFrame_bindings_length] at hout ⊢
    exact hout
  have hlk : Ω''.lookup k = some root := by simp [Env.lookup, hb]
  have hrd : Read root P (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := by
    obtain ⟨hl, hrd⟩ := hrE
    have hlk' : (Env.consAnon v Ω'').lookup (k + 1) = some root := by simp [Env.lookup, hb]
    rw [Option.some.inj (hl.symm.trans hlk')] at hrd
    exact hrd
  have hr'' : EnvRead Ω'' ⟨k, P⟩ (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := .base hlk hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : X.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hbS : (Env.consAnon nt X).bindings[k + 1]? = some (.named x, root₀) := by simpa using hb₀
  have hlS : (Env.consAnon nt X).lookup (k + 1) = some root₀ := by simp [Env.lookup, hb₀]
  rcases EnvWrite.read_cases hw hr'' with ⟨hd, hr₀⟩ | ⟨S, hS, hrS⟩ | ⟨S', hS', hne, old', hold, hW⟩
  · have hrd₀ : Read root₀ P (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := by
      obtain ⟨hl', hrd₀⟩ := hr₀
      rw [Option.some.inj (hl'.symm.trans hl₀)] at hrd₀
      exact hrd₀
    refine h ⟨k + 1, P⟩ ℓ α₀ b τ_p_0 τ_p w (.base hlS hrd₀) hcurS ⟨x, root₀, hbS, ?_⟩ hbH'
    refine hw.pinnableAlong_off hlk hl₀ ?_ hrd hal
    intro S hk hP
    subst hk hP
    exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
  · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS
    subst hk hP
    have hnt' : Read root Q nt := by
      obtain ⟨hl', hrd''⟩ := EnvWrite.read_written hw
      rw [hlk] at hl'
      cases hl'
      exact hrd''
    exact hnt S ℓ α₀ b τ_p_0 τ_p w hrS (Value.PinnableAlong.drop hal hnt') hbH'
  · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
    have hrd₀ : Read root₀ P (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w₁) := by
      obtain ⟨hl', hrd₀⟩ := hold
      rw [Option.some.inj (hl'.symm.trans hl₀)] at hrd₀
      exact hrd₀
    refine h ⟨k + 1, P⟩ ℓ α₀ b τ_p_0 τ_p w₁ (.base hlS hrd₀) hcurS ⟨x, root₀, hbS, ?_⟩ hbH'
    refine hw.pinnableAlong_off hlk hl₀ ?_ hrd hal
    intro S hk hP
    obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
    have := congrArg List.length h2
    have hP' : P = Q ++ S := hP
    rw [hP'] at this
    simp at this

theorem Env.CurHiddenPinned2V.assign {Γ : BC.LftCtx} {Ω₁ : Env} {i : Nat} {root out v_rv v_dest : Value}
    {P : PathElems} (h : Env.CurHiddenPinned2V Γ (Env.consAnon v_rv Ω₁))
    (hheld : Env.HeldHiddenPinned2V Γ [v_rv] Ω₁) (hl : Ω₁.lookup i = some root) (hr : Read root P v_dest)
    (hw : Write root P v_rv out) :
    Env.CurHiddenPinned2V Γ (Env.consAnon v_dest (Ω₁.update i out)) := by
  have hperm : (Env.consAnon v_dest (Ω₁.update i out)).folds.Perm
      (Env.consAnon v_rv Ω₁).folds := by
    rw [Env.folds_consAnon, Env.folds_consAnon]
    exact Env.folds_swap_perm hl hr hw
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_iff_of_folds_perm hperm
  exact h.writeHeld (hheld v_rv (List.mem_singleton_self _))
    (EnvWrite.base (π := ⟨i, P⟩) hl hw rfl) hh ha

end BorrowCheck.LLBCA

end
