module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SynDepthDefs372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynExit367B
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynExit360

@[expose] public section

/-! # The stored syntactic clauses from a binding offset on: the kit and the exit pass (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). The generalizations of rounds m366A / m367B
(`outer_mb_syn`: `Call/Frame/OuterMbSynEnd366.lean`, `Call/Frame/OuterMbSynSame367B.lean`,
`Call/Frame/OuterMbSynExit367B.lean`) and m360A (`outer_nf_syn`: `Call/Frame/OuterNFSynKit360.lean`,
`Call/Frame/OuterNFSynExit360.lean`) to the clauses from the binding position `n` on, with any gate
and chain environment (`Env.MbSynN_m372B`, `Env.NfSynN_m372B`, `Environment/SynDepthDefs372.lean`):
the binding-update kit (the guard `|Ω.curFrame| ≤ i` replaced by `n ≤ i`; a current-frame update is
below the offset when `|Ω.curFrame| ≤ n`) and the step transports of the End exit's pass (cascade,
WRAP, WRAP-V — its outer fold-field arm, at a state of `outer_mb_syn`, writes in activated content:
round m372B's restriction of the arm — WRAP-DR, pins). Below `Reorg/EndLifetimes/ExitLive.lean`, so
that the exit pass can thread the per-depth clauses. The End's run, metadata End, cleanup and walk
are in `Call/Frame/MbSynDepth372.lean` and `Call/Frame/NfSynDepth372.lean`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## `outer_mb_syn` -/


/-- A write keeps the current frame's length. -/
theorem EnvWrite.curLen_m372B {Ω Ω' : Env} {π : Path} {x : Value} (hw : EnvWrite Ω π x Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.curFrame_bindings_length_update _ _ _

/-- The same frames give the same current frame's length. -/
theorem Env.curLen_of_frames_m372B {Ω Ω' : Env} (h : Ω.frames = Ω'.frames) :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  have h1 := Call.Env.outOffset_of_frames 1 h
  simp only [Call.Env.outOffset] at h1
  omega

/-- The gate may shrink, the chain environment's chains may grow. -/
theorem Env.MbSynN_m372B.mono_m372B {n n' : Nat} {g g' : Lifetime → Prop} {E E' Ω : Env}
    (h : Env.MbSynN_m372B n g E Ω) (hn : n ≤ n') (hg : ∀ a, g' a → g a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) : Env.MbSynN_m372B n' g' E' Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg'
  exact Value.synMb_of_chain_m367B
    (h i x root P ℓ α₀ α τ_p_0 τ_p w (hn.trans hi) hb hr (hg α₀ hg')) hC

/-- The stored clause is the form at the current frame's length, its own gate and environment. -/
theorem Env.OuterMbSyn_m353I.toN_m372B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) :
    Env.MbSynN_m372B Ω.curFrame.bindings.length (fun a => a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) Ω Ω :=
  fun i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg =>
    h i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg.1 hg.2

/-- **Back to the stored clause** from the form at an offset below the current frame's length,
    with a gate covering the class and growing chains. -/
theorem Env.MbSynN_m372B.toMb_m372B {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.MbSynN_m372B n g E Ω) (hn : n ≤ Ω.curFrame.bindings.length)
    (hg : ∀ a, a ∉ Γ.frozen → a ∉ Env.frz Γ Ω → g a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain Ω a) : Env.OuterMbSyn_m353I Γ Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf hfz
  exact Value.synMb_of_chain_m367B
    (h i x root P ℓ α₀ α τ_p_0 τ_p w (hn.trans hi) hb hr (hg α₀ hf hfz)) hC

/-- The depth form at depth `1` and the frozen set `Γ.frozen` is the stored clause. -/
theorem Env.OuterMbSyn_m353I.toK1_m372B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) : Env.MbSynK_m372B Γ.frozen 1 Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  simp only [Call.Env.outOffset, Nat.add_zero] at hi
  exact h i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg.1 hg.2

/-- The depth form at depth `1` is the stored clause. -/
theorem Env.MbSynK_m372B.toMb1_m372B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.MbSynK_m372B Γ.frozen 1 Ω) : Env.OuterMbSyn_m353I Γ Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf hfz
  refine h i x root P ℓ α₀ α τ_p_0 τ_p w ?_ hb hr ⟨hf, hfz⟩
  simp only [Call.Env.outOffset, Nat.add_zero]
  exact hi

/-- The depth offsets grow with the depth. -/
theorem Env.outOffset_le_succ_m372B : ∀ (k : Nat) (Ω : Env),
    Call.Env.outOffset k Ω ≤ Call.Env.outOffset (k + 1) Ω
  | 0, _ => Nat.zero_le _
  | k + 1, Ω => by
      simp only [Call.Env.outOffset]
      exact Nat.add_le_add_left (Env.outOffset_le_succ_m372B k Ω.outFrames) _

/-- The current frame lies above every depth offset from `1` on. -/
theorem Env.curLen_le_outOffset_m372B (k : Nat) (Ω : Env) :
    Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω := by
  simp only [Call.Env.outOffset]
  exact Nat.le_add_right _ _

/-- **Across an update below the offset** (no hypothesis on the binding). -/
theorem Env.MbSynN_m372B.update_lt_m372B' {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {out : Value} (h : Env.MbSynN_m372B n g E Ω) (hi : i < n) :
    Env.MbSynN_m372B n g E (Ω.update i out) := by
  intro j x root P ℓ α₀ α τ_p_0 τ_p w hj hb hr hg
  refine h j x root P ℓ α₀ α τ_p_0 τ_p w hj ?_ hr hg
  cases hget : Ω.bindings[i]? with
  | none => rwa [Env.bindings_update_of_none Ω i out hget] at hb
  | some p =>
      obtain ⟨b', root'⟩ := p
      rwa [Env.bindings_update Ω i out hget, List.getElem?_set_ne (by omega)] at hb

/-! ### The binding-update transports -/

/-- **Across the update of one binding by a write** (any frame): a borrow not below the write is
    an old one (`Write.mutBorrow_back_m248B`); one below it (in the written node `x`), when the
    binding is a named one outside the current frame, is handled by `hx`. -/
theorem Env.MbSynN_m372B.update_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.MbSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : n ≤ i → ∀ x', b = .named x' →
      ∀ (Y : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), Read x Y (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → g α₀ →
      ¬ out.FoldedSpineAlong (W ++ Y) ∨ out.InArlArbContent (W ++ Y) ∨
        out.InsideFoldedHidingChainAlong E (W ++ Y) α₀) :
    Env.MbSynN_m372B n g E (Ω.update i out) := by
  intro j x' r P ℓ α₀ α τ_p_0 τ_p w hj hb hr hg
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
theorem Env.MbSynN_m372B.slotWrite_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.MbSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hs : n ≤ i → ∀ x', b = .named x' → root.SynFree_m360A W) :
    Env.MbSynN_m372B n g E (Ω.update i out) := by
  refine h.update_m372B hget hm hw fun hi x' hx Y _ _ _ _ _ _ _ _ => ?_
  rcases (hs hi x' hx).arrival_m360A hm hw Y with h1 | h2
  · exact .inl h1
  · exact .inr (.inl h2)

/-- **Across a gated write**: a mutable borrow at the written node's root was one of the old node
    (same initial lifetime, `hat`), the deeper ones are off its folded spines or in its activated
    content (`hbelow`). -/
theorem Env.MbSynN_m372B.writeGate_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.MbSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ (e : PathElem) (Y : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read x (e :: Y) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value), u = .mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) :
    Env.MbSynN_m372B n g E (Ω.update i out) := by
  refine h.update_m372B hget hm hw fun hi x' hx Y ℓ α₀ α τ_p_0 τ_p w hr hg => ?_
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
theorem Env.MbSynN_m372B.leaf_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.MbSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.MbSynN_m372B n g E (Ω.update i out) :=
  h.writeGate_m372B hget hm hw (fun e Y _ _ _ _ _ _ _ => .inl (hxS e Y))
    fun ℓ α₀ α τ_p_0 τ_p w he => absurd he (hxM ℓ α₀ α τ_p_0 τ_p w)

/-- **Across a same-shape rewrite of one binding** (any frame): a mutable borrow of the target is
    read in the source at the same path with the same initial lifetime (`hM` at the rewritten
    node; `Write.mutBorrow_fwd_tuD` below it). -/
theorem Env.MbSynN_m372B.update_same_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x nd : Value} {W : PathElems}
    (h : Env.MbSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W nd)
    (hH : Value.WalkHeadEqTuD nd x) (hH' : Value.WalkHeadEqTuD x nd)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hM : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value), nd = .mutBorrow ℓ α₀ α' τ₁ τ₂ w₀) :
    Env.MbSynN_m372B n g E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P ℓ α₀ α τ_p_0 τ_p w hle hb hrm hg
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

/-- Across a step keeping every binding from the offset on. -/
theorem Env.MbSynN_m372B.of_outer_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.MbSynN_m372B n g E Ω) (hout : ∀ j, n ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?) :
    Env.MbSynN_m372B n g E Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  exact h i x root P ℓ α₀ α τ_p_0 τ_p w hi (by rw [← hout i hi]; exact hb) hr hg

/-- Across the update of a binding below the offset. -/
theorem Env.MbSynN_m372B.update_lt_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.MbSynN_m372B n g E Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hi : i < n) :
    Env.MbSynN_m372B n g E (Ω.update i out) := by
  refine h.of_outer_m372B fun j hj => ?_
  rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne (by omega)]

/-- **Across a pointwise binding relation keeping the frames**, whose related values carry the
    value-level clause (`hR`). -/
theorem Env.MbSynN_m372B.of_forall₂_m372B {n : Nat} {g g' : Lifetime → Prop} {E E' Ω Ω' : Env}
    {R : Value → Value → Prop} (h : Env.MbSynN_m372B n g E Ω)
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
    Env.MbSynN_m372B n g' E' Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  exact hR v root hRv (fun P' ℓ' a' α' t₁ t₂ w' hr' hg' =>
    h i x v P' ℓ' a' α' t₁ t₂ w' hi hsrc hr' hg') P ℓ α₀ α τ_p_0 τ_p w hr hg


/-! ### The exit pass (`outer_mb_syn`) -/


/-- `Env.MbSynN_m372B.update_same_m372B` when the new node is no mutable borrow. -/
theorem Env.MbSynN_m372B.update_sameNo_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    {i : Nat} {b : BC.Binder} {root out x nd : Value} {W : PathElems}
    (h : Env.MbSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W nd)
    (hH : Value.WalkHeadEqTuD nd x) (hH' : Value.WalkHeadEqTuD x nd)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hno : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.MbSynN_m372B n g E (Ω.update i out) :=
  h.update_same_m372B hget hw hr hH hH' hArl fun ℓ α₀ α τ_p_0 τ_p w hx =>
    absurd hx (hno ℓ α₀ α τ_p_0 τ_p w)

/-- **A write inside an activated node's content** keeps the clause (the written path is free). -/
theorem Env.MbSynN_m372B.actWrite_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u v x : Value} {Q P : PathElems} {τ : BC.Ty}
    (h : Env.MbSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q u) (hs : u.actStored = some τ)
    (hm : Read root (Q ++ .loan :: P) v) (hw : Write root (Q ++ .loan :: P) x out) :
    Env.MbSynN_m372B n g E (Ω.update i out) :=
  h.slotWrite_m372B hget hm hw fun _ _ _ => .inr (Value.inArl_of_actStored_m360A hrK hs P)

/-! ### The live cascade -/

/-- **The clause across a step of the End exit's live cascade**, in any frame. -/
theorem Env.exitCascadeStep_mbN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hn : Ω.curFrame.bindings.length ≤ n)
    (hP : Env.MbSynN_m372B n g E Ω) : Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH⟩ := h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    obtain ⟨hH, hH', hA, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    exact hP.update_sameNo_m372B hget hw hr hH hH' (fun S hS => hS.write_skel_tuD hw hr hH hA)
      fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.update_same_m372B hget hw hr Value.walkHeadEq_mutBorrow_tuD
      Value.walkHeadEq_mutBorrow_tuD
      (fun S hS => hS.write_same_tuD hw hr Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD)
      fun _ _ _ _ _ _ he => by
        simp only [Value.mutBorrow.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, hH', hA, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    exact hP.update_sameNo_m372B hget hw hr hH hH' (fun S hS => hS.write_skel_tuD hw hr hH hA)
      fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.writeGate_m372B hget hr hw (fun e Y _ _ _ _ _ _ _ => .inl (by
      simp [Value.FoldedSpineAlong])) fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, θ₁, τs₁, τs'₁,
      vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP.update_lt_m372B' (lt_of_lt_of_le hcur hn)
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      -, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP.actWrite_m372B hget hrK hs hrAll hwAll
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, -, hs, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    exact hP.actWrite_m372B hget hrK hs hrAll hwAll

/-- **The clause along the End exit's live cascade.** -/
theorem Env.exitCascade_mbN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hn : ∀ X, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω X →
      X.curFrame.bindings.length ≤ n)
    (hP : Env.MbSynN_m372B n g E Ω) : Env.MbSynN_m372B n g E Ω₁ := by
  induction h with
  | refl => exact hP
  | tail hpre hs ih => exact Env.exitCascadeStep_mbN_m372B hs (hn _ hpre) ih

/-! ### The terminal steps and the pins -/

/-- **The clause across the End exit's terminal WRAP** (the wrapped node becomes a `⊥`). -/
theorem Env.ExitWrapStep.mbN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hP : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m372B hget hr hw (Value.bot_leaf_m360A _ _).1 fun _ _ _ _ _ _ he => by cases he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m372B hget hr hw (Value.bot_leaf_m360A _ _).1 fun _ _ _ _ _ _ he => by cases he

/-- **The clause across WRAP-V**: below an activated node (activated content), or in a folded
    field a VML (no folded spine passes it; it is no mutable borrow). -/
theorem Env.ExitWrapVStep.mbN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hP : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
    hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hget, -,
      hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrN hwP
    exact hP.leaf_m372B hget hr hw (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs)
      fun _ _ _ _ _ _ he => by cases he

/-- **The clause across WRAP-DR** (both arms): a dead borrow is a leaf. -/
theorem Env.ExitWrapDRStep.mbN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hP : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      -, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    refine hP.leaf_m372B hget hr hw hdw.leaf_m360A.1 fun _ _ _ _ _ _ he => ?_
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · cases he
    · cases he

/-- **The clause across the pins of policy P** (the pinned borrow is a leaf; any offset, gate
    and chain environment). -/
theorem Env.MbSynN_m372B.pinStable_m372B (Γ : BC.LftCtx) (n : Nat) (g : Lifetime → Prop)
    (E : Env) : Env.PinStable Γ (Env.MbSynN_m372B n g E) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  cases hw with
  | base hl' hwr hΩ =>
      rw [hl] at hl'
      cases hl'
      subst hΩ
      exact hk.leaf_m372B hget hrr hwr (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ he => by cases he)


/-! ## `outer_nf_syn` -/


/-- The gate may shrink, the offset grow, the chain environment's chains grow. -/
theorem Env.NfSynN_m372B.mono_m372B {n n' : Nat} {g g' : Lifetime → Prop} {E E' Ω : Env}
    (h : Env.NfSynN_m372B n g E Ω) (hn : n ≤ n') (hg : ∀ a, g' a → g a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) : Env.NfSynN_m372B n' g' E' Ω := by
  intro i x root P a hi hb hs hg'
  rcases h i x root P a (hn.trans hi) hb hs (hg a hg') with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.of_chain_m354A hC))

/-- The stored clause is the form at the current frame's length, its own gate and environment. -/
theorem Env.OuterNFSyn_m349I.toN_m372B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) :
    Env.NfSynN_m372B Ω.curFrame.bindings.length (fun a => a ∉ Γ.frozen) Ω Ω := h

/-- **Back to the stored clause** from the form at an offset below the current frame's length. -/
theorem Env.NfSynN_m372B.toNF_m372B {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω : Env}
    (h : Env.NfSynN_m372B n g E Ω) (hn : n ≤ Ω.curFrame.bindings.length)
    (hg : ∀ a, a ∉ Γ.frozen → g a) (hC : ∀ a, Env.chain E a ⊆ Env.chain Ω a) :
    Env.OuterNFSyn_m349I Γ Ω :=
  (h.mono_m372B hn (fun a ha => hg a ha) hC : Env.NfSynN_m372B _ (fun a => a ∉ Γ.frozen) Ω Ω)

/-- The depth form at depth `1` and the frozen set `Γ.frozen` is the stored clause. -/
theorem Env.OuterNFSyn_m349I.toK1_m372B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.NfSynK_m372B Γ.frozen 1 Ω := by
  intro i x root P a hi hb hs hg
  simp only [Call.Env.outOffset, Nat.add_zero] at hi
  exact h i x root P a hi hb hs hg

/-- The depth form at depth `1` is the stored clause. -/
theorem Env.NfSynK_m372B.toNF1_m372B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.NfSynK_m372B Γ.frozen 1 Ω) : Env.OuterNFSyn_m349I Γ Ω := by
  intro i x root P a hi hb hs hf
  refine h i x root P a ?_ hb hs hf
  simp only [Call.Env.outOffset, Nat.add_zero]
  exact hi

/-! ### The binding-update transports -/

/-- **`Env.NfSynN_m372B` across the update of one binding by a write** (any frame): the
    subjects not below the write are the old ones; a subject below it (in the written node `x`),
    when the binding is a named one outside the current frame, is landed by `hx`. -/
theorem Env.NfSynN_m372B.update_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.NfSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : n ≤ i → ∀ x', b = .named x' →
      ∀ Y a, x.LandSubjectAt Y a → g a →
      ¬ out.FoldedSpineAlong (W ++ Y) ∨ out.InArlArbContent (W ++ Y) ∨
        out.InsideFoldedHidingChainAlong E (W ++ Y) a) :
    Env.NfSynN_m372B n g E (Ω.update i out) := by
  intro j x' r P a hj hb hs hf
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨nd, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hs
      obtain ⟨w, hrw, hwn⟩ := Read.split hrn
      obtain rfl := Read.det hrw hw.readback
      exact hx hj x' rfl Y a (Value.LandSubjectAt.of_read_tuD hwn hn) hf
    · have hs₀ : root.LandSubjectAt P a :=
        Value.LandSubjectAt.write_tuD hs (Write.reverse_tuD hw hm) hWP
      exact Value.synLanded_write_m354A hw hm hWP (h j x' root P a hj hget hs₀ hf)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hj hb hs hf

/-- **`Env.NfSynN_m372B` across a write at a free slot** (the give-backs' arrivals). -/
theorem Env.NfSynN_m372B.slotWrite_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.NfSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hs : n ≤ i → ∀ x', b = .named x' → root.SynFree_m360A W) :
    Env.NfSynN_m372B n g E (Ω.update i out) := by
  refine h.update_m372B hget hm hw fun hi x' hx Y a _ _ => ?_
  rcases (hs hi x' hx).arrival_m360A hm hw Y with h1 | h2
  · exact .inl h1
  · exact .inr (.inl h2)

/-- **`Env.NfSynN_m372B` across a gated write**: the written node's subjects at its root are
    the old node's (`hat`), its deeper subjects are off its folded spines or in its activated
    content (`hbelow`). -/
theorem Env.NfSynN_m372B.writeGate_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.NfSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y a, x.LandSubjectAt (e :: Y) a →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ a, x.LandSubjectAt [] a → u.LandSubjectAt [] a) :
    Env.NfSynN_m372B n g E (Ω.update i out) := by
  refine h.update_m372B hget hm hw fun hi x' hx Y a hl hf => ?_
  subst hx
  cases Y with
  | nil =>
      rw [List.append_nil]
      rcases h i x' root W a hi hget (Value.LandSubjectAt.of_read_tuD hm (hat a hl)) hf with
        hns | harl | hfc
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp hs)
      · exact .inr (.inl (harl.write_at_m1w3 hw))
      · exact .inr (.inr (hfc.write_at_m1w3 hw))
  | cons e Y =>
      rcases hbelow e Y a hl with hns | harl
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
      · obtain ⟨Q₀, R, v, hEq, hru, hv⟩ := harl
        exact .inr (.inl ⟨W ++ Q₀, R, v, by rw [hEq, List.append_assoc],
          hw.readback.append hru, hv⟩)

/-- **`Env.NfSynN_m372B` across the write of a leaf** (no folded spine leaves the written
    node, which is no landing subject). -/
theorem Env.NfSynN_m372B.leaf_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.NfSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ x.LandSubjectAt [] a) :
    Env.NfSynN_m372B n g E (Ω.update i out) :=
  h.writeGate_m372B hget hm hw (fun e Y _ _ => .inl (hxS e Y)) fun a hl => absurd hl (hxL a)

/-- **`Env.NfSynN_m372B` across a same-shape rewrite of one binding** (any frame; the twin of
    `Env.OuterNFSyn_m349I.update_same_m354A` with the chain read in `E`). -/
theorem Env.NfSynN_m372B.update_same_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x nd : Value} {W : PathElems}
    (h : Env.NfSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W nd)
    (hH : Value.WalkHeadEqTuD nd x) (hH' : Value.WalkHeadEqTuD x nd)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hL : ∀ a, x.HardLoanAt [] a → nd.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → nd.SoftNode a) :
    Env.NfSynN_m372B n g E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P a hle hb hl hf
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hl₀ : root.LandSubjectAt P a := by
      rcases hl with h' | h'
      · obtain ⟨m, hrm, hm⟩ := h'.split_tuD
        obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
        rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
        · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hL a hm))
        · exact .inl (Value.HardLoanAt.of_read_tuD hrm' hm)
        · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hm.fwd_tuD hwZ hZ))
      · obtain ⟨m, hrm, hm⟩ := Value.softLoanAt_iff.mp h'
        obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
        refine .inr (Value.softLoanAt_iff.mpr ⟨m', hrm', ?_⟩)
        rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
        · exact hS a hm
        · exact hm
        · exact hm.fwd_tuD hwZ hZ
    rcases h j x' root P a hle hget hl₀ hf with hns | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl (hArl P harl))
    · exact .inr (.inr (hfc.write_same_tuD hw hr hH))
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hle hb hl hf

/-- `Env.NfSynN_m372B.update_same_m372B` when the new node is no landing subject. -/
theorem Env.NfSynN_m372B.update_sameNo_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x nd : Value} {W : PathElems}
    (h : Env.NfSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W nd)
    (hH : Value.WalkHeadEqTuD nd x) (hH' : Value.WalkHeadEqTuD x nd)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hno : ∀ a, ¬ x.LandSubjectAt [] a) : Env.NfSynN_m372B n g E (Ω.update i out) :=
  h.update_same_m372B hget hw hr hH hH' hArl (fun a hl => absurd (.inl hl) (hno a))
    fun a hs => absurd (.inr (Value.softLoanAt_iff.mpr ⟨x, .base rfl rfl, hs⟩)) (hno a)

/-- Across a step keeping every binding from the offset on. -/
theorem Env.NfSynN_m372B.of_outer_m372B {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.NfSynN_m372B n g E Ω) (hout : ∀ j, n ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?) :
    Env.NfSynN_m372B n g E Ω' := by
  intro i x root P a hi hb hs hf
  exact h i x root P a hi (by rw [← hout i hi]; exact hb) hs hf

/-- **Across an update below the offset** (no hypothesis on the binding). -/
theorem Env.NfSynN_m372B.update_lt_m372B' {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {out : Value} (h : Env.NfSynN_m372B n g E Ω) (hi : i < n) :
    Env.NfSynN_m372B n g E (Ω.update i out) := by
  intro j x root P a hj hb hs hf
  refine h j x root P a hj ?_ hs hf
  cases hget : Ω.bindings[i]? with
  | none => rwa [Env.bindings_update_of_none Ω i out hget] at hb
  | some p =>
      obtain ⟨b', root'⟩ := p
      rwa [Env.bindings_update Ω i out hget, List.getElem?_set_ne (by omega)] at hb

/-- **`Env.NfSynN_m372B` across a pointwise binding relation keeping the frames**, whose
    related values carry the gated clause (`hR`). -/
theorem Env.NfSynN_m372B.of_forall₂_m372B {n : Nat} {g g' : Lifetime → Prop} {E E' Ω Ω' : Env}
    {R : Value → Value → Prop} (h : Env.NfSynN_m372B n g E Ω)
    (hrel : List.Forall₂ (fun p p' : BC.Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hR : ∀ v v', R v v' →
      (∀ P a, v.LandSubjectAt P a → g a →
        ¬ v.FoldedSpineAlong P ∨ v.InArlArbContent P ∨ v.InsideFoldedHidingChainAlong E P a) →
      ∀ P a, v'.LandSubjectAt P a → g' a →
        ¬ v'.FoldedSpineAlong P ∨ v'.InArlArbContent P ∨ v'.InsideFoldedHidingChainAlong E' P a) :
    Env.NfSynN_m372B n g' E' Ω' := by
  intro i x root P a hi hb hs hf
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  exact hR v root hRv (fun P' a' hs' hf' => h i x v P' a' hi hsrc hs' hf') P a hs hf


/-! ### The exit pass -/

/-- **A write inside an activated node's content** keeps the clause (the written path is free). -/
theorem Env.NfSynN_m372B.actWrite_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u v x : Value} {Q P : PathElems} {τ : BC.Ty}
    (h : Env.NfSynN_m372B n g E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q u) (hs : u.actStored = some τ)
    (hm : Read root (Q ++ .loan :: P) v) (hw : Write root (Q ++ .loan :: P) x out) :
    Env.NfSynN_m372B n g E (Ω.update i out) :=
  h.slotWrite_m372B hget hm hw fun _ _ _ => .inr (Value.inArl_of_actStored_m360A hrK hs P)

/-! ### The live cascade -/

/-- **The clause across a step of the End exit's live cascade**, in any frame. -/
theorem Env.exitCascadeStep_nfN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hn : Ω.curFrame.bindings.length ≤ n)
    (hP : Env.NfSynN_m372B n g E Ω) : Env.NfSynN_m372B n g E Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH⟩ := h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    obtain ⟨hH, hH', hA, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    exact hP.update_sameNo_m372B hget hw hr hH hH' (fun S hS => hS.write_skel_tuD hw hr hH hA)
      (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ _ _ he => by cases he))
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.update_sameNo_m372B hget hw hr Value.walkHeadEq_mutBorrow_tuD
      Value.walkHeadEq_mutBorrow_tuD
      (fun S hS => hS.write_same_tuD hw hr Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD)
      (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ _ _ he => by cases he))
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, hH', hA, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    exact hP.update_sameNo_m372B hget hw hr hH hH' (fun S hS => hS.write_skel_tuD hw hr hH hA)
      (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ _ _ he => by cases he))
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    refine hP.writeGate_m372B hget hr hw (fun e Y a _ => .inl ?_) fun a hl => ?_
    · simp [Value.FoldedSpineAlong]
    · rcases Value.LandSubjectAt.nil_cases hl with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
      · cases he
      · cases he
      · cases he
      · simp only [Value.SoftNode] at hsn
        subst hsn
        exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_f, .base rfl rfl, .inl rfl⟩)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, θ₁, τs₁, τs'₁,
      vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP.update_lt_m372B' (lt_of_lt_of_le hcur hn)
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      -, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP.actWrite_m372B hget hrK hs hrAll hwAll
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, -, hs, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    exact hP.actWrite_m372B hget hrK hs hrAll hwAll

/-- **The clause along the End exit's live cascade.** -/
theorem Env.exitCascade_nfN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hn : ∀ X, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω X →
      X.curFrame.bindings.length ≤ n)
    (hP : Env.NfSynN_m372B n g E Ω) : Env.NfSynN_m372B n g E Ω₁ := by
  induction h with
  | refl => exact hP
  | tail hpre hs ih => exact Env.exitCascadeStep_nfN_m372B hs (hn _ hpre) ih

/-! ### The terminal steps and the pins -/

/-- **The clause across the End exit's terminal WRAP** (the wrapped node becomes a `⊥`). -/
theorem Env.ExitWrapStep.nfN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hP : Env.NfSynN_m372B n g E Ω) :
    Env.NfSynN_m372B n g E Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m372B hget hr hw (Value.bot_leaf_m360A _ _).1 (Value.bot_leaf_m360A _ _).2
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leaf_m372B hget hr hw (Value.bot_leaf_m360A _ _).1 (Value.bot_leaf_m360A _ _).2

/-- **The clause across WRAP-V** (any offset at or below the current frame, any gate): below an
    activated node (activated content), or in a folded field: in the current frame below the
    offset; in an outer frame, at a state of `outer_mb_syn` (`hB`), the new VML is in activated
    content (round m372B's restriction of the arm, `Env.WrapVFldFrame_m350B`), and no folded spine
    passes a VML. -/
theorem Env.ExitWrapVStep.nfN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat}
    {g : Lifetime → Prop} {E Ω Ω' : Env} (h : Env.ExitWrapVStep D Δ Γ Ω Ω')
    (hn : Ω.curFrame.bindings.length ≤ n) (hB : Env.OuterMbSyn_m353I Γ Ω)
    (hP : Env.NfSynN_m372B n g E Ω) : Env.NfSynN_m372B n g E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, nd, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -,
    -, hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨i, x, root, out, Q, T, nd, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hget, -,
      hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, hfr, rfl⟩ := h
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrN hwP
    refine hP.update_m372B hget hr hw fun hi _ _ Y a hl hf => ?_
    cases Y with
    | nil =>
        rcases hfr with ⟨hlt, -⟩ | ⟨-, -, -, -, -, -, harl⟩
        · exact absurd (hn.trans hi) (Nat.not_le.mpr hlt)
        · rw [List.append_nil]
          exact .inr (.inl ((harl hB x root hget).write_at_m1w3 hw))
    | cons e Y =>
        refine .inl fun hs => ?_
        have h2 := ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
        simp [Value.FoldedSpineAlong] at h2

/-- **The clause across WRAP-DR** (both arms): a dead borrow is a leaf. -/
theorem Env.ExitWrapDRStep.nfN_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat} {g : Lifetime → Prop} {E Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hP : Env.NfSynN_m372B n g E Ω) :
    Env.NfSynN_m372B n g E Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      -, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hP.actWrite_m372B hget hrK hs hr hw
  · obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    exact hP.leaf_m372B hget hr hw hdw.leaf_m360A.1 hdw.leaf_m360A.2

/-- **The clause across the pins of policy P** (the pinned borrow is a leaf). -/
theorem Env.NfSynN_m372B.pinStable_m372B (Γ : BC.LftCtx) (n : Nat) (g : Lifetime → Prop)
    (E : Env) : Env.PinStable Γ (Env.NfSynN_m372B n g E) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  cases hw with
  | base hl' hwr hΩ =>
      rw [hl] at hl'
      cases hl'
      subst hΩ
      exact hk.leaf_m372B hget hrr hwr (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ _ _ _ he => by cases he))

/-! ## The per-depth forms across a step keeping the frames, the hidden lifetimes and the anchor
    pairs -/

/-- An update keeps the depth offsets. -/
theorem Env.outOffset_update_m372B (k : Nat) (Ω : Env) (i : Nat) (v : Value) :
    Call.Env.outOffset k (Ω.update i v) = Call.Env.outOffset k Ω :=
  Call.Env.outOffset_of_frames k (Env.frames_update Ω i v).symm

/-- **`outer_mb_syn` at depth `k` from its fixed form** at the source's offset, gate and chains, the
    offsets kept and the anchor pairs and hidden lifetimes growing. -/
theorem Env.MbSynK_m372B.of_N_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.MbSynN_m372B (Call.Env.outOffset k Ω) (fun a => a ∉ F ∧ a ∉ Ω.reach F) Ω Ω')
    (hoff : Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.MbSynK_m372B F k Ω' :=
  h.mono_m372B (le_of_eq hoff.symm)
    (fun _ hg => ⟨hg.1, fun hr => hg.2 (Env.reach_mono_of_anchors subset_rfl hA hr)⟩)
    (Env.chain_sub_m354A hH hA)

/-- **`outer_nf_syn` at depth `k` from its fixed form** at the source's offset and chains. -/
theorem Env.NfSynK_m372B.of_N_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.NfSynN_m372B (Call.Env.outOffset k Ω) (fun a => a ∉ F) Ω Ω')
    (hoff : Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.NfSynK_m372B F k Ω' :=
  h.mono_m372B (le_of_eq hoff.symm) (fun _ hg => hg) (Env.chain_sub_m354A hH hA)

/-- **`outer_mb_syn` at depth `k` from its fixed form** at the source's offset, gate and chains,
    the offsets kept, the frozen-reached lifetimes and the chains growing. -/
theorem Env.MbSynK_m372B.of_N'_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.MbSynN_m372B (Call.Env.outOffset k Ω) (fun a => a ∉ F ∧ a ∉ Ω.reach F) Ω Ω')
    (hoff : Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω)
    (hR : Ω.reach F ⊆ Ω'.reach F) (hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.MbSynK_m372B F k Ω' :=
  h.mono_m372B (le_of_eq hoff.symm) (fun _ hg => ⟨hg.1, fun hr => hg.2 (hR hr)⟩) hC

/-- **`outer_nf_syn` at depth `k` from its fixed form**, the offsets kept and the chains growing. -/
theorem Env.NfSynK_m372B.of_N'_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.NfSynN_m372B (Call.Env.outOffset k Ω) (fun a => a ∉ F) Ω Ω')
    (hoff : Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) : Env.NfSynK_m372B F k Ω' :=
  h.mono_m372B (le_of_eq hoff.symm) (fun _ hg => hg) hC

/-- **The per-depth forms across the pins of policy P** (a leaf write keeping the frames, the hidden
    lifetimes and the anchor pairs). -/
theorem Env.MbSynK_m372B.pinStable_m372B (Γ : BC.LftCtx) (F : Finset Lifetime) (k : Nat) :
    Env.PinStable Γ (Env.MbSynK_m372B F k) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c hhw hget hrr hpa hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
      (by simp only [Value.anchorList, Value.folds])
  have hN := Env.MbSynN_m372B.pinStable_m372B Γ (Call.Env.outOffset k Ω)
    (fun a => a ∉ F ∧ a ∉ Ω.reach F) Ω hhw hget hrr hpa hw hk
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.MbSynK_m372B.of_N_m372B hN (Env.outOffset_update_m372B k Ω _ _)
        (fun x hx => by rw [hhid]; exact hx) fun p hp => hanc.mem_iff.mpr hp

/-- **The per-depth form of `outer_nf_syn` across the pins of policy P.** -/
theorem Env.NfSynK_m372B.pinStable_m372B (Γ : BC.LftCtx) (F : Finset Lifetime) (k : Nat) :
    Env.PinStable Γ (Env.NfSynK_m372B F k) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c hhw hget hrr hpa hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
      (by simp only [Value.anchorList, Value.folds])
  have hN := Env.NfSynN_m372B.pinStable_m372B Γ (Call.Env.outOffset k Ω) (fun a => a ∉ F) Ω hhw
    hget hrr hpa hw hk
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.NfSynK_m372B.of_N_m372B hN (Env.outOffset_update_m372B k Ω _ _)
        (fun x hx => by rw [hhid]; exact hx) fun p hp => hanc.mem_iff.mpr hp

/-! ## The End exit's pass steps are binding updates -/

/-- A step of the live cascade updates one binding. -/
theorem Env.ExitCascadeStep.update_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') : ∃ i out, Ω' = Ω.update i out := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH⟩ := h
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hL
    exact ⟨i, out, rfl⟩
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hN.toF
    exact ⟨i, out, rfl⟩
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    exact ⟨i, out, rfl⟩
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    exact ⟨i, out, rfl⟩
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hDm.toF
    exact ⟨i, out, rfl⟩
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hNR
    exact ⟨i, out, rfl⟩
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAD.pos_m339A
    exact ⟨i, out, rfl⟩
  · obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAH.pos
    exact ⟨i, out, rfl⟩

/-- The terminal WRAP updates one binding. -/
theorem Env.ExitWrapStep.update_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') : ∃ i out, Ω' = Ω.update i out := by
  rcases h with hA | hF | hC
  · obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    exact ⟨i, out, rfl⟩
  · obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    exact ⟨i, out, rfl⟩
  · obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hC
    exact ⟨i, out, rfl⟩

/-- WRAP-V updates one binding. -/
theorem Env.ExitWrapVStep.update_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') : ∃ i out, Ω' = Ω.update i out := by
  rcases h with h | h
  · obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    exact ⟨i, out, rfl⟩
  · obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    exact ⟨i, out, rfl⟩

/-- WRAP-DR updates one binding. -/
theorem Env.ExitWrapDRStep.update_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') : ∃ i out, Ω' = Ω.update i out := by
  rcases h with h | h
  · obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    exact ⟨i, out, rfl⟩
  · obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    exact ⟨i, out, rfl⟩

/-! ## The per-depth step across the pass's steps -/

/-- The live cascade keeps the frames. -/
theorem Env.exitCascade_frames_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω X : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω X) : X.frames = Ω.frames := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      obtain ⟨i, out, rfl⟩ := hs.update_m372B
      rw [Env.frames_update]
      exact ih

/-- **The per-depth step along the live cascade** (the hidden lifetimes and anchor pairs kept). -/
theorem Env.exitCascade_synStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω₁.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω₁.anchors) :
    Env.SynStep_m372B Ω Ω₁ := by
  have hn : ∀ (k : Nat) (X : Env), Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω X →
      X.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω := fun k X hX => by
    rw [Env.curLen_of_frames_m372B (Env.exitCascade_frames_m372B hX).symm]
    exact Env.curLen_le_outOffset_m372B k Ω
  have hoff : ∀ k, Call.Env.outOffset k Ω₁ = Call.Env.outOffset k Ω := fun k =>
    Call.Env.outOffset_of_frames k (Env.exitCascade_frames_m372B hch).symm
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B
      (Env.exitCascade_mbN_m372B hch (hn k) hK) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B
      (Env.exitCascade_nfN_m372B hch (hn k) hK) (hoff _) hH hA⟩

/-- **The per-depth step across the terminal WRAP.** -/
theorem Env.ExitWrapStep.synStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' := by
  obtain ⟨i, out, hΩ⟩ := h.update_m372B
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k => by
    rw [hΩ]
    exact Env.outOffset_update_m372B k Ω i out
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B (h.mbN_m372B hK) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B (h.nfN_m372B hK) (hoff _) hH hA⟩

/-- **The per-depth step across WRAP-V**, at a state of `outer_mb_syn` (its outer fold-field arm). -/
theorem Env.ExitWrapVStep.synStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hB : Env.OuterMbSyn_m353I Γ Ω)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' := by
  obtain ⟨i, out, hΩ⟩ := h.update_m372B
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k => by
    rw [hΩ]
    exact Env.outOffset_update_m372B k Ω i out
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B (h.mbN_m372B hK) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B
      (h.nfN_m372B (Env.curLen_le_outOffset_m372B k Ω) hB hK) (hoff _) hH hA⟩

/-- **The per-depth step across WRAP-DR.** -/
theorem Env.ExitWrapDRStep.synStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' := by
  obtain ⟨i, out, hΩ⟩ := h.update_m372B
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k => by
    rw [hΩ]
    exact Env.outOffset_update_m372B k Ω i out
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B (h.mbN_m372B hK) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B (h.nfN_m372B hK) (hoff _) hH hA⟩

/-- **The per-depth step across a pin-stable sequence of pins** (`Env.PinStable`'s carrier). -/
theorem Env.SynStep_m372B.of_pins_m372B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hK : ∀ K : Env → Prop, Env.PinStable Γ K → K Ω → K Ω') : Env.SynStep_m372B Ω Ω' :=
  ⟨fun F k h => hK _ (Env.MbSynK_m372B.pinStable_m372B Γ F (k + 1)) h,
    fun F k h => hK _ (Env.NfSynK_m372B.pinStable_m372B Γ F (k + 1)) h⟩

/-! ## The per-depth forms across a step keeping the frames below the current one -/

/-- **`outer_mb_syn` from depth `1` on across a step keeping the frames below the current one**,
    the hidden lifetimes and anchor pairs growing. -/
theorem Env.MbSynK_m372B.of_outFrames_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.MbSynK_m372B F (k + 1) Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.MbSynK_m372B F (k + 1) Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  simp only [Call.Env.outOffset, hout] at hi
  have hc' : Ω'.curFrame.bindings.length ≤ i := le_trans (Nat.le_add_right _ _) hi
  have hj : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  rcases h (i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length) x root P ℓ α₀ α
      τ_p_0 τ_p w (by simp only [Call.Env.outOffset]; omega)
      (by rw [Env.bindings_outer_m354A Ω hj, Nat.add_sub_cancel, ← hout,
        ← Env.bindings_outer_m354A Ω' hc']; exact hb) hr
      ⟨hg.1, fun h' => hg.2 (Env.reach_mono_of_anchors subset_rfl hA h')⟩ with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.of_chain_m354A (Env.chain_sub_m354A hH hA)))

/-- **`outer_nf_syn` from depth `1` on across a step keeping the frames below the current one.** -/
theorem Env.NfSynK_m372B.of_outFrames_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.NfSynK_m372B F (k + 1) Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.NfSynK_m372B F (k + 1) Ω' := by
  intro i x root P a hi hb hs hg
  simp only [Call.Env.outOffset, hout] at hi
  have hc' : Ω'.curFrame.bindings.length ≤ i := le_trans (Nat.le_add_right _ _) hi
  have hj : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  rcases h (i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length) x root P a
      (by simp only [Call.Env.outOffset]; omega)
      (by rw [Env.bindings_outer_m354A Ω hj, Nat.add_sub_cancel, ← hout,
        ← Env.bindings_outer_m354A Ω' hc']; exact hb) hs hg with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.of_chain_m354A (Env.chain_sub_m354A hH hA)))

/-- **The per-depth step across a step keeping the frames below the current one.** -/
theorem Env.SynStep_m372B.of_outFrames_m372B {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.SynStep_m372B Ω Ω' :=
  ⟨fun _ _ h => h.of_outFrames_m372B hout hH hA, fun _ _ h => h.of_outFrames_m372B hout hH hA⟩

/-- **The per-depth carry across a step keeping the frames below the current one.** -/
theorem Env.SynCarry_m372B.of_outFrames_m372B {B : Finset Lifetime} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames)
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.SynCarry_m372B B Ω Ω' :=
  (Env.SynStep_m372B.of_outFrames_m372B hout hH hA).toCarry B

/-- `Env.SynCarry_m372B.of_outFrames_m372B` with the hidden lifetimes and anchor pairs compared up
    to membership. -/
theorem Env.SynCarry_m372B.of_outFramesIff_m372B {B : Finset Lifetime} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames)
    (hH : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.SynCarry_m372B B Ω Ω' :=
  Env.SynCarry_m372B.of_outFrames_m372B hout (fun x hx => (hH x).mpr hx) fun p hp => (hA p).mpr hp

/-- The hiding-chain disjunct of a subject of an unchanged binding is kept across a change keeping
    the anchor pairs (an anchor-pair target is hidden; a fold of the binding still hides its
    lifetimes). -/
theorem Value.InsideFoldedHidingChainAlong.anc_m372B {Ω Ω' : Env} {i : Nat} {b : BC.Binder}
    {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.InsideFoldedHidingChainAlong Ω P a) (hb : Ω'.bindings[i]? = some (b, root))
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : root.InsideFoldedHidingChainAlong Ω' P a := by
  obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := h
  refine ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩
  rcases hη with hη | ⟨η, hm, hc⟩
  · exact .inl hη
  · have hl : Ω'.lookup i = some root := by simp [Env.lookup, hb]
    exact .inr ⟨η, hm, Env.chain_of_hidden hA
      (fun y z hyz _ => Env.mem_hidden_of_mem_anchors (hA _ hyz)) hc
      (Env.mem_hidden_of_lookup hl η (hrQ.hidden_subset η (by simp [Value.hidden, hm])))⟩

/-- **`outer_mb_syn` from depth `1` on across a step keeping the frames below the current one and
    the anchor pairs** (the hidden lifetimes may shrink in the current frame: an anchor-pair target
    is hidden). -/
theorem Env.MbSynK_m372B.of_outFramesAnc_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.MbSynK_m372B F (k + 1) Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.MbSynK_m372B F (k + 1) Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  simp only [Call.Env.outOffset, hout] at hi
  have hc' : Ω'.curFrame.bindings.length ≤ i := le_trans (Nat.le_add_right _ _) hi
  have hj : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  rcases h (i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length) x root P ℓ α₀ α
      τ_p_0 τ_p w (by simp only [Call.Env.outOffset]; omega)
      (by rw [Env.bindings_outer_m354A Ω hj, Nat.add_sub_cancel, ← hout,
        ← Env.bindings_outer_m354A Ω' hc']; exact hb) hr
      ⟨hg.1, fun h' => hg.2 (Env.reach_mono_of_anchors subset_rfl hA h')⟩ with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.anc_m372B hb hA))

/-- **`outer_nf_syn` from depth `1` on across a step keeping the frames below the current one and
    the anchor pairs.** -/
theorem Env.NfSynK_m372B.of_outFramesAnc_m372B {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    (h : Env.NfSynK_m372B F (k + 1) Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.NfSynK_m372B F (k + 1) Ω' := by
  intro i x root P a hi hb hs hg
  simp only [Call.Env.outOffset, hout] at hi
  have hc' : Ω'.curFrame.bindings.length ≤ i := le_trans (Nat.le_add_right _ _) hi
  have hj : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  rcases h (i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length) x root P a
      (by simp only [Call.Env.outOffset]; omega)
      (by rw [Env.bindings_outer_m354A Ω hj, Nat.add_sub_cancel, ← hout,
        ← Env.bindings_outer_m354A Ω' hc']; exact hb) hs hg with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.anc_m372B hb hA))

/-- **The per-depth step across a step keeping the frames below the current one and the anchor
    pairs.** -/
theorem Env.SynStep_m372B.of_outFramesAnc_m372B {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' :=
  ⟨fun _ _ h => h.of_outFramesAnc_m372B hout hA, fun _ _ h => h.of_outFramesAnc_m372B hout hA⟩

/-- **The per-depth carry across a step keeping the frames below the current one and the anchor
    pairs.** -/
theorem Env.SynCarry_m372B.of_outFramesAnc_m372B {B : Finset Lifetime} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.SynCarry_m372B B Ω Ω' :=
  (Env.SynStep_m372B.of_outFramesAnc_m372B hout hA).toCarry B

end BorrowCheck.LLBCA

end
