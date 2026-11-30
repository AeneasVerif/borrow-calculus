module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynEnd360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynWalk360
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReachPersistEnd

@[expose] public section

/-! # `outer_mb_syn` from the End's entry to every state of the post-phase walk (round m366A)

Proof-only (`reports/bc3-wA-m366.md`, round B4 of design D3, `reports/bc3-wI-m353.md` cp. 6 / 9).
The stored clause `Env.OuterMbSyn_m353I` (`outer_mb_syn`) at the End's entry (the field
`Env.SimInvariant.outerMbSyn`) holds at every reached state of B8's post-phase walk
(`Env.OuterMbSyn_m353I.walkState_m366A`). The clause is carried with its gate fixed at the entry
(`α₀ ∉ Γ.frozen ∪ frz(Γ, Ω₀)`) and its hiding chain read in the entry environment
(`Env.OuterMbSynIn_m366A`, the borrow twin of m360A's `Env.OuterNFSynIn_m360A`); the run's end
restores both (the frozen set is kept by the End, `frz` and the anchor chains only grow):
* the hard shared-borrow batch writes dead shared borrows (leaves);
* every rule of `DirectReorgEnd` (`DirectReorgEnd.mbSyn_m366A`): leaves (no folded spine below,
  no mutable borrow at the written node) and same-shape rewrites (a mutable borrow of the target is
  one of the source) keep it; every give-back writes at a FREE slot (`Env.SlotFreeAt_m360A`, from
  m360A's run fact `Env.RunSyn_m360A` carried alongside); ReorgEnd-ReservedBorrow-Activate at
  `res = true` writes an activated reserved borrow (all below it is activated content), at
  `res = false` a mutable borrow at a soft slot (free by the companion fact);
* the metadata End (borrows pulled back with their initial lifetime), the closing drop of the dead
  hidden shared loans (one removal at a time, at the shifted path);
* every step of the post-phase walk: W, ARL-LIFT and AW update a current-frame binding (round I1),
  DEAD-RIGHT-F writes a dead borrow (no folded spine below it).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The clause with its gate and chain environment fixed -/

/-- Proof-only (round m366A): **`outer_mb_syn` with a fixed gate `g` and the hiding chain read in
    `E`**. At `g = (· ∉ Γ.frozen ∪ frz(Γ, Ω))` and `E = Ω` it is `Env.OuterMbSyn_m353I Γ Ω`
    (`Env.OuterMbSyn_m353I.toIn_m366A`). -/
def Env.OuterMbSynIn_m366A (g : Lifetime → Prop) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
    ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨ root.InsideFoldedHidingChainAlong E P α₀

/-- The stored clause is the fixed form at its own gate and environment. -/
theorem Env.OuterMbSyn_m353I.toIn_m366A {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) :
    Env.OuterMbSynIn_m366A (fun a => a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) Ω Ω :=
  fun i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg =>
    h i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg.1 hg.2

/-- **Back to the stored clause**: the gate covers the class of `(Γ, Ω)`, the chains grew. -/
theorem Env.OuterMbSynIn_m366A.toMb_m366A {Γ : BC.LftCtx} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hg : ∀ a, a ∉ Γ.frozen → a ∉ Env.frz Γ Ω → g a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain Ω a) : Env.OuterMbSyn_m353I Γ Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf hfz
  rcases h i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr (hg α₀ hf hfz) with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.of_chain_m354A hC))

/-- The chain environment may grow. -/
theorem Env.OuterMbSynIn_m366A.chain_m366A {g : Lifetime → Prop} {E E' Ω : Env}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    Env.OuterMbSynIn_m366A g E' Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  rcases h i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.of_chain_m354A hC))

/-! ### The binding-update transports -/

/-- **Across the update of one binding by a write** (any frame): a borrow not below the write is
    an old one (`Write.mutBorrow_back_m248B`); one below it (in the written node `x`), when the
    binding is a named one outside the current frame, is handled by `hx`. -/
theorem Env.OuterMbSynIn_m366A.update_m366A {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' →
      ∀ (Y : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read x Y (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
      ¬ out.FoldedSpineAlong (W ++ Y) ∨ out.InArlArbContent (W ++ Y) ∨
        out.InsideFoldedHidingChainAlong E (W ++ Y) α₀) :
    Env.OuterMbSynIn_m366A g E (Ω.update i out) := by
  intro j x' r P ℓ α₀ α τ_p_0 τ_p w hj hb hr hg
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨m, hrm, hmY⟩ := Read.split hr
      obtain rfl := Read.det hrm hw.readback
      exact hx hj x' rfl Y ℓ α₀ α τ_p_0 τ_p w hmY hg
    · obtain ⟨w₀, hr₀⟩ := Write.mutBorrow_back_m248B hw hm hr hWP
      exact Value.synLanded_write_m354A hw hm hWP
        (h j x' root P ℓ α₀ α τ_p_0 τ_p w₀ hj hget hr₀ hg)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P ℓ α₀ α τ_p_0 τ_p w hj hb hr hg

/-- **Across a write at a free slot** (the give-backs' arrivals). -/
theorem Env.OuterMbSynIn_m366A.slotWrite_m366A {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' → root.SynFree_m360A W) :
    Env.OuterMbSynIn_m366A g E (Ω.update i out) := by
  refine h.update_m366A hget hm hw fun hi x' hx Y _ _ _ _ _ _ _ _ => ?_
  rcases (hs hi x' hx).arrival_m360A hm hw Y with h1 | h2
  · exact .inl h1
  · exact .inr (.inl h2)

/-- **Across a gated write**: a mutable borrow at the written node's root was one of the old node
    (same initial lifetime, `hat`), the deeper ones are off its folded spines or in its activated
    content (`hbelow`). -/
theorem Env.OuterMbSynIn_m366A.writeGate_m366A {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ (e : PathElem) (Y : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read x (e :: Y) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value), u = .mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) :
    Env.OuterMbSynIn_m366A g E (Ω.update i out) := by
  refine h.update_m366A hget hm hw fun hi x' hx Y ℓ α₀ α τ_p_0 τ_p w hr hg => ?_
  subst hx
  cases Y with
  | nil =>
      rw [List.append_nil]
      have hxe : Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w = x := Read.det hr (.base rfl rfl)
      obtain ⟨α', τ₁, τ₂, w₀, rfl⟩ := hat ℓ α₀ α τ_p_0 τ_p w hxe.symm
      rcases h i x' root W ℓ α₀ α' τ₁ τ₂ w₀ hi hget hm hg with hns | harl | hfc
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp hs)
      · exact .inr (.inl (harl.write_at_m1w3 hw))
      · exact .inr (.inr (hfc.write_at_m1w3 hw))
  | cons e Y =>
      rcases hbelow e Y ℓ α₀ α τ_p_0 τ_p w hr with hns | harl
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
      · obtain ⟨Q₀, R, v, hEq, hru, hv⟩ := harl
        exact .inr (.inl ⟨W ++ Q₀, R, v, by rw [hEq, List.append_assoc],
          hw.readback.append hru, hv⟩)

/-- **Across the write of a leaf** (no folded spine leaves the written node, which is no mutable
    borrow). -/
theorem Env.OuterMbSynIn_m366A.leaf_m366A {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.OuterMbSynIn_m366A g E (Ω.update i out) :=
  h.writeGate_m366A hget hm hw (fun e Y _ _ _ _ _ _ _ => .inl (hxS e Y))
    fun ℓ α₀ α τ_p_0 τ_p w he => absurd he (hxM ℓ α₀ α τ_p_0 τ_p w)

/-- **Across a same-shape rewrite of one binding** (any frame): a mutable borrow of the target is
    read in the source at the same path with the same initial lifetime (`hM` at the rewritten
    node; `Write.mutBorrow_fwd_tuD` below it). -/
theorem Env.OuterMbSynIn_m366A.update_same_m366A {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value), n = .mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) :
    Env.OuterMbSynIn_m366A g E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P ℓ α₀ α τ_p_0 τ_p w hle hb hrm hg
  rw [Env.curFrame_bindings_length_update] at hle
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hr₀ : ∃ (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value),
        Read root P (.mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) := by
      obtain ⟨m', hrm', hk⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
      rcases hk with ⟨-, hmx, hmn⟩ | hmm | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨α', τ₁, τ₂, w₀, hn⟩ := hM ℓ α₀ α τ_p_0 τ_p w hmx.symm
        rw [hmn, hn] at hrm'
        exact ⟨α', τ₁, τ₂, w₀, hrm'⟩
      · rw [hmm] at hrm'
        exact ⟨α, τ_p_0, τ_p, w, hrm'⟩
      · obtain ⟨w', hw'⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
        rw [hw'] at hrm'
        exact ⟨α, τ_p_0, τ_p, w', hrm'⟩
    obtain ⟨α', τ₁, τ₂, w₀, hr₀⟩ := hr₀
    rcases h j x' root P ℓ α₀ α' τ₁ τ₂ w₀ hle hget hr₀ hg with hns | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl (hArl P harl))
    · exact .inr (.inr (hfc.write_same_tuD hw hr hH))
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P ℓ α₀ α τ_p_0 τ_p w hle hb hrm hg

/-- Across a step keeping every outer binding (the current frame's length too). -/
theorem Env.OuterMbSynIn_m366A.of_outFrames_m366A {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.OuterMbSynIn_m366A g E Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings) :
    Env.OuterMbSynIn_m366A g E Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  have hi' : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  refine h _ x root P ℓ α₀ α τ_p_0 τ_p w hi' ?_ hr hg
  rw [Env.bindings_outer_m354A Ω hi', Nat.add_sub_cancel, ← hout,
    ← Env.bindings_outer_m354A Ω' hi]
  exact hb

/-- **Across a pointwise binding relation keeping the frames**, whose related values carry the
    value-level clause (`hR`). -/
theorem Env.OuterMbSynIn_m366A.of_forall₂_m366A {g g' : Lifetime → Prop} {E E' Ω Ω' : Env}
    {R : Value → Value → Prop} (h : Env.OuterMbSynIn_m366A g E Ω)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hrel : List.Forall₂ (fun p p' : BC.Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hR : ∀ v v', R v v' →
      (∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
        ¬ v.FoldedSpineAlong P ∨ v.InArlArbContent P ∨ v.InsideFoldedHidingChainAlong E P α₀) →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g' α₀ →
        ¬ v'.FoldedSpineAlong P ∨ v'.InArlArbContent P ∨
          v'.InsideFoldedHidingChainAlong E' P α₀) :
    Env.OuterMbSynIn_m366A g' E' Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  exact hR v root hRv (fun P' ℓ' a' α' t₁ t₂ w' hr' hg' =>
    h i x v P' ℓ' a' α' t₁ t₂ w' (hlen ▸ hi) hsrc hr' hg') P ℓ α₀ α τ_p_0 τ_p w hr hg

/-! ### Environment-level forms -/

/-- Across an environment write at a free slot. -/
theorem Env.OuterMbSynIn_m366A.envSlot_m366A {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.OuterMbSynIn_m366A g E Ω) (hw : EnvWrite Ω π x Ω')
    (hs : Env.SlotFreeAt_m360A Ω π) : Env.OuterMbSynIn_m366A g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.slotWrite_m366A hget hu hwr fun hi x' hx => by
    subst hx
    exact hs x' root hi hget

/-- Across an environment write of a leaf. -/
theorem Env.OuterMbSynIn_m366A.envLeaf_m366A {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.OuterMbSynIn_m366A g E Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : Env.OuterMbSynIn_m366A g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.leaf_m366A hget hu hwr hxS hxM

/-- Across an environment write of an activated reserved borrow (everything below it is activated
    content). -/
theorem Env.OuterMbSynIn_m366A.envArb_m366A {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value} (h : Env.OuterMbSynIn_m366A g E Ω)
    (hw : EnvWrite Ω π (.activatedResBorrow α τ_p β τ_f c) Ω') :
    Env.OuterMbSynIn_m366A g E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.writeGate_m366A hget hu hwr (fun e Y _ _ _ _ _ _ hrn => .inr (Value.arb_below_m360A hrn))
    fun _ _ _ _ _ _ he => by cases he

/-- Across an environment same-shape rewrite. -/
theorem Env.OuterMbSynIn_m366A.envSame_m366A {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.OuterMbSynIn_m366A g E Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hA : Value.AnchorHeadEqTuD u x)
    (hM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value), u = .mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) :
    Env.OuterMbSynIn_m366A g E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.update_same_m366A hget hwr hu hH hH' (fun S hS' => hS'.write_same_tuD hwr hu hH hA) hM

/-- Across an environment same-shape rewrite whose new node is no mutable borrow. -/
theorem Env.OuterMbSynIn_m366A.envSameNo_m366A {g : Lifetime → Prop} {E Ω Ω' : Env} {π : Path}
    {x u : Value} (h : Env.OuterMbSynIn_m366A g E Ω) (hr : EnvRead Ω π u)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hA : Value.AnchorHeadEqTuD u x)
    (hxM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : Env.OuterMbSynIn_m366A g E Ω' :=
  h.envSame_m366A hr hw hH hH' hA fun ℓ α₀ α τ_p_0 τ_p w he => absurd he (hxM ℓ α₀ α τ_p_0 τ_p w)

/-- The node kinds that are mutable borrows. -/
def Value.isMb_m366A : Value → Bool
  | .mutBorrow .. => true
  | _ => false

/-- A node of another kind is no mutable borrow. -/
theorem Value.notMb_of_m366A {x : Value} (hx : x.isMb_m366A = false) :
    ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  intro ℓ α₀ α τ_p_0 τ_p w he
  subst he
  simp [Value.isMb_m366A] at hx

/-! ### One step of the End run -/

/-- **`outer_mb_syn` (fixed form) across ReorgEnd-EnlargeCyclicSets** (every write is a cyclic
    node: no folded spine below it, no mutable borrow). -/
theorem EnlargeCyclicSets.mbSyn_m366A {g : Lifetime → Prop} {G : BC.LftCtx} {E Ω Ω' : Env}
    (h : EnlargeCyclicSets G Ω Ω') (hM : Env.OuterMbSynIn_m366A g E Ω) :
    Env.OuterMbSynIn_m366A g E Ω' := by
  induction h with
  | refl => exact hM
  | tail _ hs ih =>
      cases hs with
      | mutable _ _ _ _ hw₁ hw₂ =>
          exact (ih.envLeaf_m366A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.notMb_of_m366A rfl)).envLeaf_m366A hw₂
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (Value.notMb_of_m366A rfl)
      | reserved _ _ _ _ hw₁ hw₂ =>
          exact (ih.envLeaf_m366A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.notMb_of_m366A rfl)).envLeaf_m366A hw₂
            (fun _ _ h => by simp [Value.FoldedSpineAlong] at h) (Value.notMb_of_m366A rfl)

/-- **`outer_mb_syn` (fixed form) across one step of the End run** (every rule of
    `DirectReorgEnd`), given m360A's run fact at the step's source for the free slots: leaves and
    same-shape rewrites keep it; every give-back writes its content at a free slot (a hard or soft
    loan of a dying lifetime, neither frozen nor hidden: `hdy`; or a soft slot), carried across the
    step's first write at a disjoint path; the activation writes an activated reserved borrow or,
    at `res = false`, a mutable borrow at a soft slot. -/
theorem DirectReorgEnd.mbSyn_m366A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {g : Lifetime → Prop}
    {E a b : Env} (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunSyn_m360A Γ E a) (hM : Env.OuterMbSynIn_m366A g E a) :
    Env.OuterMbSynIn_m366A g E b := by
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) →
      α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden := fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  cases h with
  | deadMutBorrow _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | pinnedMutBorrowReset _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | deadShrBorrow _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | shrBorrowKeep _ _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | shrBorrowKill _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | @shrLoan π vis ℓ α v hr _ hw =>
      have hc : ∀ e, (Value.shrLoan vis ℓ none v).childAt e = (Value.shrLoan vis ℓ α v).childAt e :=
        fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      have hsp : ∀ e, (Value.shrLoan vis ℓ α v).FoldedSpineAlong [e] ↔
          (Value.shrLoan vis ℓ none v).FoldedSpineAlong [e] := fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD
        Iff.rfl
      have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD Iff.rfl
      exact hM.envSameNo_m366A hr hw hhe.1 hhe'.1 hhe.2 (Value.notMb_of_m366A rfl)
  | mutBorrowKeep hr _ _ hw =>
      exact hM.envSame_m366A hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨_, _, _, _, rfl⟩
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeaf_m366A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m366A hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hM.envSlot_m366A hw (hR.1.slotAt_m360A hl
        (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | @fakeMutLoan π α v hr _ hw =>
      have hc : ∀ e, (Value.fakeMutLoan none v).childAt e = (Value.fakeMutLoan α v).childAt e :=
        fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      have hsp : ∀ e, (Value.fakeMutLoan α v).FoldedSpineAlong [e] ↔
          (Value.fakeMutLoan none v).FoldedSpineAlong [e] := fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      have hhe := Value.headEq_of_inert_m23 hc hsp Value.inert_fakeMutLoan_tuD
        Value.inert_fakeMutLoan_tuD Iff.rfl
      have hhe' := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hsp e).symm)
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD Iff.rfl
      exact hM.envSameNo_m366A hr hw hhe.1 hhe'.1 hhe.2 (Value.notMb_of_m366A rfl)
  | cyclicMutBorrowKeep _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | cyclicMutLoan _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeaf_m366A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m366A hw₂ ((hR.1.slotAt_m360A hl
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2).envWrite_m360A hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hM.envLeaf_m366A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m366A hw₂ ((hR.2.slotAt_m360A hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite_m360A
        hw₁ hdisj)
  | resBorrowKeep _ _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      have h₁ := hM.envSlot_m366A hw₁ (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot_m366A hw₂ ((hR.2.slotAt_m360A hb
            (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b
          exact h₁.envArb_m366A hw₂
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).LandSubjectAt
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩)
        | false => exact .inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l, .base rfl rfl⟩)
      exact hM.envSlot_m366A hw (hR.1.slotAt_m360A hl hsub (hdead hdα).1 (hdead hdα).2.1
        (hdead hdα).2.2)
  | cyclicResBorrow hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hM.envLeaf_m366A hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
      exact h₁.envSlot_m366A hw₂ ((hR.2.slotAt_m360A hb
        (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite_m360A hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hM.envSlot_m366A hw (hR.1.slotAt_m360A hl
        (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hdead hβ₀).1 (hdead hβ₀).2.1
        (hdead hβ₀).2.2)
  | cyclicResBorrowKeep _ _ _ hw =>
      exact hM.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.notMb_of_m366A rfl)
  | activatedResBorrow hr _ _ hw =>
      exact hM.envSameNo_m366A hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 Value.headEq_activatedResBorrow_tuD.2
        (Value.notMb_of_m366A rfl)
  | resLoanKeep hr _ _ hw =>
      exact hM.envSameNo_m366A hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        Value.headEq_resLoan_tuD.2.1 (Value.notMb_of_m366A rfl)
  | activatedResLoan hr _ _ hw =>
      exact hM.envSameNo_m366A hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 Value.headEq_activatedResLoan_tuD.2
        (Value.notMb_of_m366A rfl)
  | enlargeCyclicSets he => exact EnlargeCyclicSets.mbSyn_m366A he hM

/-! ### The run, the batch -/

/-- **`outer_mb_syn` (fixed form) with m360A's run fact along the End's checked run.** -/
theorem ReorgEnd.Checked.mbSyn_m366A {Δ : TyVarCtx} {G Γ : BC.LftCtx} {g : Lifetime → Prop}
    {E Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hdy : ∀ a, ReorgEnd.Checked D Δ G Ω a →
      ∀ α₀, α₀ ∉ G.live → α₀ ∉ Γ.frozen ∧ α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunSyn_m360A Γ E Ω) (hM : Env.OuterMbSynIn_m366A g E Ω) :
    Env.RunSyn_m360A Γ E Ω' ∧ Env.OuterMbSynIn_m366A g E Ω' := by
  induction hc with
  | refl => exact ⟨hR, hM⟩
  | tail hprefix hlast ih =>
      exact ⟨hlast.2.2.1.runSyn_m360A (hdy _ hprefix) ih.1,
        hlast.2.2.1.mbSyn_m366A (hdy _ hprefix) ih.1 ih.2⟩

/-- **`outer_mb_syn` (fixed form) across the ending of the hard shared borrows** (dead shared
    borrows written). -/
theorem ShrEnvEnd.mbSyn_m366A {G : BC.LftCtx} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hs : ShrEnvEnd G Ω Ω') (hM : Env.OuterMbSynIn_m366A g E Ω) :
    Env.OuterMbSynIn_m366A g E Ω' := by
  induction hs with
  | refl => exact hM
  | tail _ hst ih =>
      cases hst with
      | kill _ _ hw =>
          exact ih.envLeaf_m366A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            (Value.notMb_of_m366A rfl)

/-! ### The metadata End and the dead-hidden cleanup -/

/-- **Across the metadata End** (borrows pulled back with their initial lifetime, spines pulled
    back, activated contents and hiding folds carried forward). -/
theorem Env.OuterMbSynIn_m366A.endLifetimes_m366A {g : Lifetime → Prop} {G : BC.LftCtx}
    {E Ω Ω' : Env} (h : Env.OuterMbSynIn_m366A g E Ω) (hE : Env.EndLifetimes D G Ω Ω') :
    Env.OuterMbSynIn_m366A g E Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    have h1 := Call.Env.outOffset_of_frames 1 hE.1
    simp only [Call.Env.outOffset] at h1
    omega
  refine h.of_forall₂_m366A hlen hE.2 fun v v' hv hsyn P ℓ α₀ α τ_p_0 τ_p w hr hg => ?_
  obtain ⟨r, hr₀, hrel⟩ := Value.EndLifetimes.read_back_tu P hv hr
  obtain ⟨τ₁, τ₂, w₀, rfl⟩ := Value.EndLifetimes.mutBorrow_back_tu hrel
  rcases hsyn P ℓ α₀ α τ₁ τ₂ w₀ hr₀ hg with hns | harl | hfc
  · exact .inl fun hsp => hns (hv.foldedSpineAlong_back_tu P hsp)
  · exact .inr (.inl (harl.endShape hv))
  · exact .inr (.inr (hfc.endShape hv fun _ _ h => h))

/-- **The value-level clause across the removal of one shared loan node** (at the shifted path). -/
theorem Value.mbSyn_slRemove_m366A {E : Env} {big small : Value} {g : Lifetime → Prop}
    (h : Value.SlRemoveTuD big small)
    (hb : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read big P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
      ¬ big.FoldedSpineAlong P ∨ big.InArlArbContent P ∨ big.InsideFoldedHidingChainAlong E P α₀) :
    ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read small P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
      ¬ small.FoldedSpineAlong P ∨ small.InArlArbContent P ∨
        small.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨W, m, vis, ℓs, αs, hr, hw⟩ := h
  intro P ℓ α₀ α τ_p_0 τ_p w hm hg
  obtain ⟨P', hP, hc⟩ := PathElems.ShiftTuD.exists_tuD W P
  obtain ⟨n', hn', hk⟩ := Read.slFwd_tuD hr hw hm hP fun he he' => by
    obtain ⟨Y, hY, rfl⟩ := hc (he ▸ List.prefix_refl W)
    simp at he'
  have hbig : ∃ w', Read big P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    rcases hk with rfl | ⟨Z, hZ, hwZ⟩
    · exact ⟨w, hn'⟩
    · obtain ⟨w', hw'⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
      rw [hw'] at hn'
      exact ⟨w', hn'⟩
  obtain ⟨w', hbig⟩ := hbig
  rcases hb P' ℓ α₀ α τ_p_0 τ_p w' hbig hg with hns | harl | hfc
  · exact .inl fun hs => hns (Value.FoldedSpineAlong.slFwd_tuD hr hw hs hP)
  · exact .inr (.inl (Value.InArlArbContent.slBack_tuD hr hw harl hP))
  · exact .inr (.inr (Value.InsideFoldedHidingChainAlong.slBack_tuD hr hw hfc hP))

/-- **Across the dead-hidden cleanup.** -/
theorem Env.OuterMbSynIn_m366A.dropDeadHidden_m366A {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.OuterMbSynIn_m366A g E Ω) : Env.OuterMbSynIn_m366A g E Ω.dropDeadHidden := by
  change Env.OuterMbSynIn_m366A g E (Ω.mapValuesTuD Value.dropDeadHidden)
  have hlen : (Ω.mapValuesTuD Value.dropDeadHidden).curFrame.bindings.length =
      Ω.curFrame.bindings.length := by
    have h1 := Call.Env.outOffset_of_frames 1 (Env.mapValuesTuD_frames Value.dropDeadHidden Ω).symm
    simp only [Call.Env.outOffset] at h1
    omega
  refine h.of_forall₂_m366A (R := fun v v' => v' = v.dropDeadHidden) hlen
    ((Env.mapValuesTuD_forall₂ Value.dropDeadHidden Ω).imp fun _ _ h => h) ?_
  intro v v' hvv' hsyn
  subst hvv'
  have key : ∀ {a b : Value}, Relation.ReflTransGen Value.SlRemoveTuD a b →
      (∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read a P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
        ¬ a.FoldedSpineAlong P ∨ a.InArlArbContent P ∨ a.InsideFoldedHidingChainAlong E P α₀) →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read b P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
        ¬ b.FoldedSpineAlong P ∨ b.InArlArbContent P ∨ b.InsideFoldedHidingChainAlong E P α₀ := by
    intro a b hab
    induction hab with
    | refl => exact fun h => h
    | tail _ hs ih => exact fun h => Value.mbSyn_slRemove_m366A hs (ih h)
  exact key (Value.dropDeadHidden_chain_tuD v) hsyn

/-! ### The walk -/

/-- **`outer_mb_syn` (fixed form) across a DEAD-RIGHT-F step** (the written dead borrow keeps the
    old borrow below it, off every folded spine). -/
theorem Env.OuterMbSynIn_m366A.foldDeadRight_m366A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {g : Lifetime → Prop} {E : Env} {i : Nat} {Ω Ω' : Env}
    (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω') (h : Env.OuterMbSynIn_m366A g E Ω) :
    Env.OuterMbSynIn_m366A g E Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  exact h.leaf_m366A hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs) (Value.notMb_of_m366A rfl)

/-- **`outer_mb_syn` (fixed form) across a step of the post-phase walk**: W, ARL-LIFT and AW
    update a current-frame binding (round I1: their relations' last conjunct), DEAD-RIGHT-F writes
    a dead borrow. No invariant needed: the gate and the chain environment are fixed. -/
theorem Env.OuterMbSynIn_m366A.postWalkStep_m366A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (h : Env.OuterMbSynIn_m366A g E Ω) :
    Env.OuterMbSynIn_m366A g E Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD
  · obtain ⟨i, out, hi, rfl⟩ := hW.cur_m364A
    exact h.of_outFrames_m366A (by rw [Env.outFrames_update_of_lt Ω i out hi])
  · exact h.foldDeadRight_m366A hfd
  · obtain ⟨i, out, hi, rfl⟩ := hAL.cur_m364A
    exact h.of_outFrames_m366A (by rw [Env.outFrames_update_of_lt Ω i out hi])
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hAW.rootData
    exact h.of_outFrames_m366A (by rw [Env.outFrames_update_of_lt Ω i out hi])
  · obtain ⟨i, x, root, out, -, hi, -, rfl⟩ := hRD.rootData
    exact h.of_outFrames_m366A (by rw [Env.outFrames_update_of_lt Ω i out hi])

/-- `outer_mb_syn` (fixed form) along the post-phase walk. -/
theorem Env.OuterMbSynIn_m366A.postWalk_m366A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω')
    (h : Env.OuterMbSynIn_m366A g E Ω) : Env.OuterMbSynIn_m366A g E Ω' := by
  induction hwalk with
  | refl => exact h
  | tail _ hstep ih => exact ih.postWalkStep_m366A hstep

/-! ### At the walk's states -/

/-- **`outer_mb_syn` at every reached state of the post-phase walk, from `sim_inv` at the End's
    entry** (round m366A, B4's first half): the field `outer_mb_syn` in its fixed form (gate
    `α₀ ∉ Γ.frozen ∪ frz(Γ, Ω₀)`, chain read in `Ω₀`) with m360A's run fact (for the free slots)
    across the ending of the hard shared borrows and the checked End run (the dying lifetimes are
    neither frozen — `BC.NoOutliveFrozen` — nor hidden), the metadata End, the dead-hidden cleanup
    and the walk; at the walk's state `Ω₁` the frozen set is `Γ`'s, `frz` only grew
    (`Env.outerProt_persist'`, then the walk keeps the hidden lifetimes and the anchor pairs: `hh`,
    `ha`) and so did the anchor chains. No row. -/
theorem Env.OuterMbSyn_m353I.walkState_m366A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Tr : Nat → Lifetime → Prop} {Ω₀ Ω_b Ω_f Ω Ω₁ : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω.dropDeadHidden Ω₁)
    (hh : Ω₁.hidden = Ω.dropDeadHidden.hidden)
    (ha : Ω₁.anchors.Perm Ω.dropDeadHidden.anchors) :
    Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁ := by
  have hnf : Env.OuterNFSyn_m349I Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.outerNFSyn
  have hmb : Env.OuterMbSyn_m353I Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.outerMbSyn
  have hwf : Env.WellFormedAndLive D Δ Γ Ω₀ := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hR₁ : Env.RunSyn_m360A Γ Ω₀ Ω_b :=
    hbatch.runSyn_m360A ⟨hnf.toIn_m360A, Env.OuterSoftSyn_m360A.entry_m360A hinv.closedCycles hwf⟩
  have hM₁ := hbatch.mbSyn_m366A hmb.toIn_m366A
  have hM₂ : Env.OuterMbSynIn_m366A (fun a => a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω₀) Ω₀ Ω_f := by
    refine (hsteps.mbSyn_m366A (fun a ha α₀ hα => ⟨fun hf => hα ?_, fun hh' => hα ?_,
      fun hh' => hα ?_⟩) hR₁ hM₁).2
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hgroup.frozen_live hf))
    · have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω₀ :=
        ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans ha.toReorgEnd)
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh'
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr hh')
  have hM₃ := ((hM₂.endLifetimes_m366A hend).dropDeadHidden_m366A).postWalk_m366A hwalk
  have hfz : (Γ.endLifetimes Alpha).frozen = Γ.frozen := by
    rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen]
  have hfr : Γ.frozen ⊆ (Γ.kill Alpha).live := by
    rw [← hgroup.killSet_frozen]
    exact (Γ.kill Alpha).frozenLive
  have hfrz : Env.frz Γ Ω₀ ⊆ Env.frz (Γ.endLifetimes Alpha) Ω₁ :=
    (Env.outerProt_persist' (D := D) (Δ := Δ) hbatch hsteps hend hfr (List.Perm.refl _)).trans
      (Env.frz_mono_of_sub (fun x hx => by rw [hfz]; exact hx) (fun x hx => by rw [hh]; exact hx)
        fun p hp => ha.mem_iff.mpr hp)
  have hC₀ : Env.ChainSubTuD Ω₀ Ω.dropDeadHidden := fun x _ hx =>
    Env.chainSub_dropDeadHidden_tuD Ω 0 x (hend.chainSub_tuD 0 x
      (hsteps.chainSub_m360A x (hbatch.chainSub_m360A x hx)))
  have hC₁ : ∀ a, Env.chain Ω.dropDeadHidden a ⊆ Env.chain Ω₁ a :=
    Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) fun p => ha.mem_iff
  refine hM₃.toMb_m366A (fun a hf hz => ⟨fun h' => hf (by rw [hfz]; exact h'), fun h' => hz (hfrz h')⟩)
    fun a => (hC₀ a).trans (hC₁ a)

end BorrowCheck.LLBCA

end
